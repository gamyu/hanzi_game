"""看字读音 (read aloud): server-side checking with Vosk and a closed grammar.

The browser records one utterance (16 kHz mono 16-bit WAV) and posts it to
/api/asr/read_aloud. For every question we build a small grammar of single
characters: one entry for the target reading and distractor entries for the
target's other readings, the same syllable in other tones, confusable
syllables (n/l, z/zh, in/ing, ...) and a few fillers. The recogniser has to
pick exactly one entry, and the verdict compares that entry's toned pinyin
with the target.

Grammar entries are chosen so that no entry can stand for a wrong reading of
the target: the target entry always has exactly one reading (the target
character itself when it is monophonic, otherwise a monophonic stand-in with
the same toned syllable), every other reading of a 多音字 target is an
explicit distractor, and no distractor can be read as the target pinyin.
A question whose grammar cannot meet these rules (no monophonic stand-in, a
missing distractor for one of the target's other readings, neutral-tone
targets) is still checked for feedback but is marked not gradable; the app
avoids such questions and settles them as neutral (never +1, never reset).

Configuration (environment):
  READ_ALOUD_ASR   vosk (default) | off
  VOSK_MODEL_DIR   default <repo>/models/vosk-model-small-cn-0.22

`vosk` is optional: it is imported lazily, and a missing package or model
only makes status() report available=False.
"""
import array
import importlib.util
import json
import logging
import math
import os
import sys
import threading
import time
import unicodedata
import wave
from collections import namedtuple
from functools import lru_cache

import pypinyin
from pypinyin import Style

log = logging.getLogger(__name__)

SAMPLE_RATE = 16000
MAX_SECONDS = 6
MIN_SECONDS = 0.15
# A 6 s clip is 192 KB of PCM; allow for the WAV header and multipart overhead.
MAX_UPLOAD_BYTES = 44 + SAMPLE_RATE * 2 * MAX_SECONDS + 16 * 1024
MIN_VOICED_MS = 100

_DEFAULT_MODEL_DIR = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "models", "vosk-model-small-cn-0.22"
)

_TONE_MARKS = {
    "ā": ("a", 1), "á": ("a", 2), "ǎ": ("a", 3), "à": ("a", 4),
    "ē": ("e", 1), "é": ("e", 2), "ě": ("e", 3), "è": ("e", 4),
    "ī": ("i", 1), "í": ("i", 2), "ǐ": ("i", 3), "ì": ("i", 4),
    "ō": ("o", 1), "ó": ("o", 2), "ǒ": ("o", 3), "ò": ("o", 4),
    "ū": ("u", 1), "ú": ("u", 2), "ǔ": ("u", 3), "ù": ("u", 4),
    "ǖ": ("ü", 1), "ǘ": ("ü", 2), "ǚ": ("ü", 3), "ǜ": ("ü", 4),
    "ń": ("n", 2), "ň": ("n", 3), "ǹ": ("n", 4), "ḿ": ("m", 2),
}

INITIAL_CONFUSE = [("n", "l"), ("l", "n"), ("zh", "z"), ("z", "zh"), ("ch", "c"), ("c", "ch"),
                   ("sh", "s"), ("s", "sh"), ("f", "h"), ("h", "f"), ("r", "l")]
FINAL_CONFUSE = [("ing", "in"), ("in", "ing"), ("eng", "en"), ("en", "eng"),
                 ("ang", "an"), ("an", "ang")]
# Filler syllables spread over the vowel space absorb out-of-set readings.
FILLER_BASES = ["ma", "bu", "di", "ge", "ke", "tou", "xiao", "yue", "shui", "gang", "pen",
                "chuan", "nü", "qiong", "zai", "wo"]
N_FILLERS = 8


def split_tone(py):
    """'hǎo' -> ('hao', 3); neutral tone -> 5."""
    base, tone = [], 5
    for c in unicodedata.normalize("NFC", str(py or "")).strip().lower():
        if c in _TONE_MARKS:
            b, tone = _TONE_MARKS[c]
            base.append(b)
        elif c == "v":
            base.append("ü")
        elif "1" <= c <= "5":
            tone = int(c)
        else:
            base.append(c)
    return "".join(base), tone


@lru_cache(maxsize=20000)
def readings(ch):
    """All pypinyin readings of one character (toned, NFC), default first."""
    r = pypinyin.pinyin(ch, style=Style.TONE, heteronym=True)
    out = []
    for py in (r[0] if r else []):
        py = unicodedata.normalize("NFC", py)
        if py not in out:
            out.append(py)
    return tuple(out)


# ---------------------------------------------------------------------------
# Configuration / lazy model
# ---------------------------------------------------------------------------

_checker = None
_checker_lock = threading.Lock()
_checker_error = ""


def asr_mode():
    return (os.environ.get("READ_ALOUD_ASR") or "vosk").strip().lower()


def model_dir():
    return os.path.expanduser(os.environ.get("VOSK_MODEL_DIR") or _DEFAULT_MODEL_DIR)


def status():
    """Cheap availability check (does not load the model)."""
    out = {"available": False, "engine": None, "max_seconds": MAX_SECONDS}
    if asr_mode() != "vosk":
        out["reason"] = "off"
    elif _checker_error:
        out["reason"] = "load_failed"
    elif not os.path.isdir(model_dir()):
        out["reason"] = "no_model"
    elif importlib.util.find_spec("vosk") is None:
        out["reason"] = "no_vosk"
    else:
        out["available"] = True
        out["engine"] = "vosk"
    return out


def get_checker():
    """Load the model once per process (thread-safe). None when unavailable."""
    global _checker, _checker_error
    if not status()["available"]:
        return None
    if _checker is None:
        with _checker_lock:
            if _checker is None and not _checker_error:
                t0 = time.time()
                try:
                    _checker = ReadAloudChecker(model_dir())
                    log.info("read-aloud ASR model loaded in %.2fs", time.time() - t0)
                except Exception as e:  # missing/broken vosk package or model
                    _checker_error = f"{type(e).__name__}: {e}"
                    log.exception("read-aloud ASR model failed to load")
    return _checker


# ---------------------------------------------------------------------------
# Audio
# ---------------------------------------------------------------------------

def read_wav(raw):
    """Validate a WAV upload and return its 16 kHz mono s16le PCM bytes."""
    import io
    try:
        with wave.open(io.BytesIO(raw)) as w:
            if w.getframerate() != SAMPLE_RATE or w.getnchannels() != 1 or w.getsampwidth() != 2:
                raise ValueError("需要 16 kHz 单声道 16 位 WAV")
            n = w.getnframes()
            if n > SAMPLE_RATE * (MAX_SECONDS + 0.5):
                raise ValueError("录音太长")
            if n < SAMPLE_RATE * MIN_SECONDS:
                raise ValueError("录音太短")
            pcm = w.readframes(n)
    except (wave.Error, EOFError) as e:
        raise ValueError("不是有效的 WAV 文件") from e
    if len(pcm) < 2 * int(SAMPLE_RATE * MIN_SECONDS):
        raise ValueError("录音太短")
    return pcm[: len(pcm) - (len(pcm) % 2)]


def voiced_ms(pcm):
    """Milliseconds of audible audio (20 ms frames above an adaptive floor).

    Used server-side to tell 'no speech' (not counted as a try) from an
    unclear reading, so the client cannot claim silence."""
    samples = array.array("h")
    samples.frombytes(pcm)
    if sys.byteorder == "big":
        samples.byteswap()
    frame = SAMPLE_RATE // 50
    levels = []
    for off in range(0, len(samples) - frame + 1, frame):
        seg = samples[off:off + frame]
        levels.append(math.sqrt(sum(x * x for x in seg) / frame))
    if not levels:
        return 0
    floor = sorted(levels)[len(levels) // 10]
    threshold = max(150.0, floor * 3.0)  # 150/32768 ~ -47 dBFS
    return 20 * sum(1 for v in levels if v > threshold)


# ---------------------------------------------------------------------------
# Grammar construction and decoding
# ---------------------------------------------------------------------------

# strict: grammar labels that are real readings of the target character (the
# 多音字 mistakes); the "3rd tone heard as 2nd" allowance never applies to them.
Plan = namedtuple("Plan", "entries target_entry gradable reason strict", defaults=(frozenset(),))


def _gb2312_chars():
    """GB2312 level-1 (common) characters first, then level 2."""
    for level, his in ((0, range(0xB0, 0xD8)), (1, range(0xD8, 0xF8))):
        for hi in his:
            for lo in range(0xA1, 0xFF):
                try:
                    yield level, bytes([hi, lo]).decode("gb2312")
                except UnicodeDecodeError:
                    continue


class ReadAloudChecker:
    def __init__(self, model_dir_path):
        from vosk import KaldiRecognizer, Model, SetLogLevel  # optional dependency
        SetLogLevel(-1)
        self._recognizer_cls = KaldiRecognizer
        self.model = Model(model_dir_path)
        # toned pinyin -> candidate characters in the model vocabulary.
        # Preference: the pinyin is the character's default reading, common
        # (GB2312 level 1) characters, then fewest readings.
        cands = {}
        for order, (level, ch) in enumerate(_gb2312_chars()):
            rs = readings(ch)
            if not rs or not self.in_vocab(ch):
                continue
            for py in rs:
                cands.setdefault(py, []).append((py != rs[0], level, len(rs), order, ch))
        self.cands = {py: [c[-1] for c in sorted(v)] for py, v in cands.items()}
        self.by_base = {}
        for py in self.cands:
            b, t = split_tone(py)
            if t in (1, 2, 3, 4):
                self.by_base.setdefault(b, []).append(py)
        for b in self.by_base:
            self.by_base[b].sort(key=lambda p: split_tone(p)[1])
        self._plans = {}
        self._plans_lock = threading.Lock()

    def in_vocab(self, ch):
        return self.model.vosk_model_find_word(ch) != -1

    def _confusable_bases(self, base):
        out = set()
        for a, b in INITIAL_CONFUSE:
            if base.startswith(a) and not (a in ("z", "c", "s") and base.startswith(a + "h")):
                out.add(b + base[len(a):])
        for a, b in FINAL_CONFUSE:
            if base.endswith(a) and not (a in ("in", "en", "an") and base.endswith(a + "g")):
                out.add(base[: -len(a)] + b)
        out.discard(base)
        return sorted(b for b in out if b in self.by_base)

    def _pick(self, label, forbid, taken, target_base=None, allow_rare=False):
        """A character readable as `label` whose other readings avoid `forbid`
        (used for distractors; forbid always holds the target pinyin).

        The decoder pronounces a character by its default reading, so only
        characters whose default reading is `label` are used -- except for a
        required 多音字 reading (allow_rare) that no such character has. A
        character that can also be read with the target's syllable is never
        used for a different syllable (a tone slip must not be heard as a
        wrong syllable)."""
        label_base = split_tone(label)[0]
        for rare_ok in ((False, True) if allow_rare else (False,)):
            for ch in self.cands.get(label, ()):
                if ch in taken:
                    continue
                rs = readings(ch)
                if not rs or (rs[0] != label and not rare_ok):
                    continue
                if forbid & (set(rs) - {label}):
                    continue
                if (target_base and label_base != target_base
                        and any(split_tone(r)[0] == target_base for r in rs)):
                    continue
                return ch
        return None

    def plan(self, target_char, target_pinyin):
        key = (target_char, target_pinyin)
        p = self._plans.get(key)
        if p is None:
            p = self._build_plan(target_char, unicodedata.normalize("NFC", target_pinyin))
            with self._plans_lock:
                if len(self._plans) > 5000:
                    self._plans.clear()
                self._plans[key] = p
        return p

    def _build_plan(self, target_char, py):
        base, tone = split_tone(py)
        gradable, reason = True, ""
        if tone == 5:
            gradable, reason = False, "neutral_tone"
        other = [r for r in readings(target_char) if r != py]
        entries = {}
        target_entry = None
        if tone != 5:
            # The target entry must have exactly one reading (the target):
            # the character itself when it is monophonic, else a stand-in.
            if readings(target_char) == (py,) and self.in_vocab(target_char):
                target_entry = target_char
            else:
                target_entry = next((ch for ch in self.cands.get(py, ()) if readings(ch) == (py,)), None)
        if not target_entry:
            gradable = False
            reason = reason or "no_target_entry"
            # Feedback only: the character itself (it may accept other readings).
            if self.in_vocab(target_char):
                target_entry = target_char
            else:
                target_entry = next(iter(self.cands.get(py, ())), None)
        if not target_entry:
            return Plan({}, None, False, reason or "unsupported")
        entries[target_entry] = py
        target_readings = set(readings(target_entry))

        def add(label, required):
            if label == py or label in entries.values():
                return True
            if label in target_readings:
                # The target entry itself can be read this way: ambiguous.
                return not required
            ch = self._pick(label, {py}, set(entries), base, allow_rare=required)
            if ch is None:
                return not required
            entries[ch] = label
            return True

        for r in other:  # 多音字: every other reading is an explicit distractor
            if split_tone(r)[1] == 5 and tone != 5:
                continue
            if not add(r, True) and gradable:
                gradable, reason = False, f"no_distractor:{r}"
        for p in self.by_base.get(base, []):
            add(p, False)
        for cb in self._confusable_bases(base):
            for p in self.by_base[cb]:
                add(p, False)
        fillers = [b for b in FILLER_BASES if b != base and b in self.by_base]
        h = sum(map(ord, target_char))  # deterministic per character
        for b in fillers[:N_FILLERS]:
            pys = self.by_base[b]
            add(pys[h % len(pys)], False)
        # Invariant: no non-target entry can be read as the target pinyin.
        for ch, label in entries.items():
            if ch != target_entry and py in readings(ch):
                raise AssertionError(f"leaky distractor {ch} for {target_char} {py}")
        strict = frozenset(r for r in other if r != py)
        return Plan(entries, target_entry, gradable, reason, strict)

    def gradable(self, target_char, target_pinyin):
        return self.plan(target_char, target_pinyin).gradable

    def check(self, pcm, target_char, target_pinyin):
        """Decode one utterance against the question grammar.

        verdict: correct | tone | wrong | unclear | unsupported."""
        t0 = time.time()
        py = unicodedata.normalize("NFC", target_pinyin)
        plan = self.plan(target_char, py)
        out = {
            "verdict": "unsupported", "heard": "", "heard_pinyin": None,
            "target_pinyin": py, "gradable": plan.gradable, "reason": plan.reason,
            "grammar_size": len(plan.entries) + 1,
        }
        if not plan.entries:
            return out
        grammar = list(plan.entries) + ["[unk]"]
        rec = self._recognizer_cls(self.model, SAMPLE_RATE, json.dumps(grammar, ensure_ascii=False))
        rec.SetMaxAlternatives(6)
        for i in range(0, len(pcm), 8000):
            rec.AcceptWaveform(pcm[i:i + 8000])
        res = json.loads(rec.FinalResult())
        alts = res.get("alternatives") or []
        top = (alts[0].get("text") or "").strip() if alts else (res.get("text") or "").strip()
        out["heard"] = top
        label = plan.entries.get(top)
        base, tone = split_tone(py)
        if not label:
            verdict = "unclear"  # nothing, [unk], or several words (hedging)
        else:
            out["heard_pinyin"] = label
            hb, ht = split_tone(label)
            if hb != base:
                verdict = "wrong"
            elif ht == tone or (tone == 3 and ht == 2 and label not in plan.strict):
                # An isolated 3rd tone is often realised/decoded as 2nd --
                # unless that 2nd tone is another reading of a 多音字.
                verdict = "correct"
            else:
                verdict = "tone"
        out["verdict"] = verdict
        out["decode_ms"] = round((time.time() - t0) * 1000)
        return out


# ---------------------------------------------------------------------------
# Per-attempt policy (pure; the app keeps the history on the attempt row)
# ---------------------------------------------------------------------------

MAX_UNCLEAR = 3
MAX_COUNTED_TRIES = 6


def decide(history, current, gradable):
    """Decide what one counted try means for the attempt.

    history: earlier counted tries [{"v": verdict, "py": heard_pinyin}, ...]
    current: this try {"v", "py"}; verdict in correct|tone|wrong|unclear.
    Returns (final, outcome, reason); outcome is a _settle_attempt outcome
    when final ('correct' | 'wrong' | 'neutral'), else None.

    - correct: +1 only when no tone/wrong try came before (no tone cycling).
    - tone: one retry for practice, then neutral.
    - wrong: one retry; two 'wrong' tries settle 'wrong' (a tone slip
      followed by a wrong syllable stays neutral).
    - unclear: up to MAX_UNCLEAR tries, then neutral -- or 'wrong' when an
      earlier try was already a wrong syllable (mumbling after 再读一次 must
      not dodge the result a skip would have).
    - questions that are not gradable never end with +1 or a reset.
    """
    tries = list(history) + [current]
    v = current.get("v")
    misses = [t for t in tries if t.get("v") in ("tone", "wrong")]
    if v == "correct":
        if not gradable:
            return True, "neutral", "practice_correct"
        if len(misses):
            return True, "neutral", "correct_after_miss"
        return True, "correct", "correct"
    if len(tries) >= MAX_COUNTED_TRIES:
        return True, "neutral", "too_many_tries"
    if v == "tone":
        if len(misses) >= 2:
            return True, "neutral", "tone_final"
        return False, None, "tone_retry"
    if v == "wrong":
        if len(misses) >= 2:
            prev = misses[-2]
            if gradable and prev.get("v") == "wrong":
                return True, "wrong", "wrong_final"
            return True, "neutral", "miss_final"
        return False, None, "wrong_retry"
    unclear = sum(1 for t in tries if t.get("v") not in ("correct", "tone", "wrong"))
    if unclear >= MAX_UNCLEAR:
        if gradable and any(t.get("v") == "wrong" for t in tries):
            return True, "wrong", "wrong_then_unclear"
        return True, "neutral", "unclear_final"
    return False, None, "unclear_retry"


def judge_transcripts(alternatives, target_char, target_pinyin, target_polyphonic):
    """Tone-aware check of Web Speech transcripts (practice feedback only).

    Looks at the top 3 alternatives, each at most 2 Han characters. A
    character counts as the target reading when it is the (non-polyphonic)
    target itself or a character whose default/only reading is the target
    pinyin. Returns {verdict: correct|unsure|tone|wrong|unclear, heard,
    heard_pinyin}."""
    py = unicodedata.normalize("NFC", str(target_pinyin or ""))
    base, _tone = split_tone(py)
    best = {"verdict": "unclear", "heard": "", "heard_pinyin": None}
    rank = {"unclear": 0, "wrong": 1, "tone": 2, "unsure": 3, "correct": 4}
    for alt in list(alternatives or [])[:3]:
        han = [c for c in str(alt)[:40] if "㐀" <= c <= "鿿"]
        if not han or len(han) > 2:
            continue
        for ch in han:
            rs = readings(ch)
            if ch == target_char:
                found = ("unsure", py) if target_polyphonic else ("correct", py)
            elif rs and (rs[0] == py or (py in rs and len(rs) == 1)):
                found = ("correct", py)
            elif py in rs:
                found = ("unsure", py)
            elif any(split_tone(r)[0] == base for r in rs):
                found = ("tone", next(r for r in rs if split_tone(r)[0] == base))
            else:
                found = ("wrong", rs[0] if rs else None)
            if rank[found[0]] > rank[best["verdict"]]:
                best = {"verdict": found[0], "heard": ch, "heard_pinyin": found[1]}
    return best
