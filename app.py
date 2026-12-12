# Copyright 2026 Huan Jin
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

import asyncio
from dotenv import load_dotenv

load_dotenv()
import base64
import hashlib
import io
import json
import os
import random
import re
import secrets
import atexit
import smtplib
import socket
import subprocess
from functools import lru_cache
import psycopg
import psycopg.sql
from psycopg.rows import dict_row
from psycopg.types.json import Jsonb
import urllib.request
from datetime import date, datetime, timedelta
from datetime import time as dt_time
from decimal import Decimal
from email.message import EmailMessage
from contextlib import contextmanager
import time as _time_mod
import unicodedata
from zoneinfo import ZoneInfo

# --- App-local time zone ("homework day" boundaries, daily de-dup) ---
# The family is in US Eastern; the server (EC2) runs in UTC. Every "today"
# must use this zone, not the host's local date.
APP_TZ_NAME = (os.environ.get("APP_TZ") or "America/New_York").strip()
if not re.fullmatch(r"[A-Za-z0-9_+\-/]+", APP_TZ_NAME):
    APP_TZ_NAME = "America/New_York"
try:
    APP_TZ = ZoneInfo(APP_TZ_NAME)
except Exception:
    APP_TZ_NAME = "America/New_York"
    APP_TZ = ZoneInfo(APP_TZ_NAME)


def _now():
    """Timezone-aware current time in APP_TZ."""
    return datetime.now(APP_TZ)


def _today():
    """The app-local calendar date (APP_TZ)."""
    return _now().date()


def _today_str():
    return _today().isoformat()


def _local_day_bounds(day=None):
    """Return tz-aware [start, end) datetimes of an APP_TZ calendar day."""
    day = day or _today()
    start = datetime.combine(day, dt_time.min, tzinfo=APP_TZ)
    end = datetime.combine(day + timedelta(days=1), dt_time.min, tzinfo=APP_TZ)
    return start, end


def _local_date_sql(column):
    """SQL expression: APP_TZ calendar date of a TIMESTAMP (without tz) column.

    TIMESTAMP columns are filled by CURRENT_TIMESTAMP, i.e. stored as wall
    time of the DB session TimeZone (UTC on the server). Convert from that
    zone to APP_TZ before taking the date. APP_TZ_NAME is validated above.
    """
    return (f"(({column} AT TIME ZONE current_setting('TimeZone')) "
            f"AT TIME ZONE '{APP_TZ_NAME}')::date")

# Hard-coded admin destination for contact-us messages (per product spec).
ADMIN_CONTACT_EMAIL = "jinhuanjoy@gmail.com"

import bcrypt
import edge_tts
import hmac as _hmac
from flask import Flask, Response, g, jsonify, make_response, redirect, render_template, request, session, url_for
from characters import CHARACTERS
from words import WORDS

# --- Build lesson/unit structure for grades that have lesson tags ---
# Parse comments from words.py source to extract lesson mapping
LESSON_DATA = {}  # grade -> {lesson_num -> {"识字": [...], "词语": [...]}}
UNIT_MAP = {}     # grade -> {unit_name -> [lesson_nums]}


def _build_lesson_data():
    """Parse words.py source comments to build lesson structure."""
    import re
    words_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "words.py")
    with open(words_path, "r", encoding="utf-8") as f:
        lines = f.readlines()

    grade = None
    current_tag = None  # (type, lesson_num)
    grade_data = {}

    for line in lines:
        s = line.strip()
        # Detect grade section
        gm = re.match(r'"([\u4e00-\u9fff]+)":\s*\[', s)
        if gm:
            if grade and grade_data:
                LESSON_DATA[grade] = grade_data
            grade = gm.group(1)
            grade_data = {}
            current_tag = None
            continue

        # Detect lesson comment
        cm = re.match(r'#\s*(识字表|词语表)\s*-\s*第(\d+)课', s)
        if cm:
            table_type = "识字" if cm.group(1) == "识字表" else "词语"
            lesson_num = int(cm.group(2))
            current_tag = (table_type, lesson_num)
            if lesson_num not in grade_data:
                grade_data[lesson_num] = {"识字": [], "词语": []}
            continue

        # Skip 语文园地 comments
        if re.match(r'#\s*(识字表|词语表)\s*-\s*语文园地', s):
            current_tag = None
            continue

        # Parse word entry
        wm = re.match(r'\{"word":\s*"(.+?)",\s*"pinyin":\s*"(.+?)"\}', s)
        if wm and current_tag:
            table_type, lesson_num = current_tag
            grade_data[lesson_num][table_type].append({
                "word": wm.group(1), "pinyin": wm.group(2),
            })

    if grade and grade_data:
        LESSON_DATA[grade] = grade_data



_build_lesson_data()

# --- Build homework lesson structure for ALL grades ---
HOMEWORK_LESSONS = {}  # grade -> {lesson_num: {"识字": [...], "词语": [...]}}

GRADE_ORDER = [
    "一年级上", "一年级下", "二年级上", "二年级下",
    "三年级上", "三年级下", "四年级上", "四年级下",
    "五年级上", "五年级下", "六年级上", "六年级下",
]


def _build_homework_lessons():
    """Build homework lesson data for all grades, auto-chunking where needed."""
    CHUNK_SIZE = 10
    for grade in CHARACTERS:
        if grade in LESSON_DATA and LESSON_DATA[grade]:
            HOMEWORK_LESSONS[grade] = LESSON_DATA[grade]
        else:
            chars = CHARACTERS.get(grade, [])
            words_list = WORDS.get(grade, [])
            char_entries = [{"word": c["char"], "pinyin": c["pinyin"]} for c in chars]
            ciyu_list = [w for w in words_list if len(w["word"]) >= 2]
            char_chunks = [char_entries[i:i + CHUNK_SIZE] for i in range(0, len(char_entries), CHUNK_SIZE)]
            word_chunks = [ciyu_list[i:i + CHUNK_SIZE] for i in range(0, len(ciyu_list), CHUNK_SIZE)]
            num_lessons = max(len(char_chunks), len(word_chunks), 1)
            lessons = {}
            for i in range(num_lessons):
                ln = i + 1
                shizi = char_chunks[i] if i < len(char_chunks) else []
                ciyu = word_chunks[i] if i < len(word_chunks) else []
                lessons[ln] = {"识字": shizi, "词语": ciyu}
            HOMEWORK_LESSONS[grade] = lessons

    # Build combined recognition pool per lesson (识字表 + 写字表 all entries)
    for grade, lessons in HOMEWORK_LESSONS.items():
        for ln, data in lessons.items():
            combined = list(data.get("识字", []))
            for entry in data.get("词语", []):
                # Add individual characters from 词语 that aren't already in 识字
                existing_chars = {e["word"] for e in combined}
                if len(entry["word"]) == 1 and entry["word"] not in existing_chars:
                    combined.append(entry)
                elif len(entry["word"]) >= 2:
                    # Also add multi-char words for pinyin annotation practice
                    combined.append(entry)
            data["认字"] = combined


_build_homework_lessons()


# --- Multi-pronunciation character detection (多音字) ---
MULTI_PINYIN = {}  # char -> set of pinyins (only true multi-pronunciation chars)

# The curated 多音字 hints (MULTI_PINYIN_EXAMPLES) and 同音词 hints
# (HOMOPHONE_HINTS) now live in pinyin_hints.py so the teacher can edit
# them without touching backend code. See that file's header comments
# for the format and editing guidelines.
from pinyin_hints import HOMOPHONE_HINTS, MULTI_PINYIN_EXAMPLES  # noqa: E402,F401


def _pinyin_has_other_word(pinyin: str, target_word: str) -> bool:
    """True if any other known multi-char word shares this pinyin.

    WORDS is the writing pool, but students also know words from the
    per-character example lists in CHARACTERS. Those examples can be valid
    homophones of a writing answer, e.g. 浇水/胶水, so include them when
    deciding whether a meaning hint is needed.
    """
    return any(word != target_word for word in _known_words_by_pinyin().get(pinyin, set()))


@lru_cache(maxsize=1)
def _known_words_by_pinyin() -> dict[str, set[str]]:
    char_pinyins: dict[str, set[str]] = {}

    def add_char_pinyin(ch: str, py: str):
        if ch and py:
            char_pinyins.setdefault(ch, set()).add(py)

    for chars in CHARACTERS.values():
        for c in chars:
            add_char_pinyin(c.get("char", ""), c.get("pinyin", ""))
    for ws in WORDS.values():
        for w in ws:
            syllables = (w.get("pinyin") or "").split()
            if len(w.get("word", "")) == len(syllables):
                for ch, py in zip(w["word"], syllables):
                    add_char_pinyin(ch, py)
    for ch, readings in MULTI_PINYIN_EXAMPLES.items():
        for py in readings:
            add_char_pinyin(ch, py)

    word_pinyins: dict[str, set[str]] = {}

    def add_word(word: str, py: str):
        if len(word or "") >= 2 and py:
            word_pinyins.setdefault(word, set()).add(py)

    for ws in WORDS.values():
        for w in ws:
            add_word(w.get("word", ""), w.get("pinyin", ""))

    def infer_word_pinyin(word: str) -> str:
        syllables = []
        for ch in word:
            readings = char_pinyins.get(ch, set())
            if len(readings) != 1:
                return ""
            syllables.append(next(iter(readings)))
        return " ".join(syllables)

    # Example words such as 胶水 are not always in WORDS, but they still
    # create real ambiguity for 看拼音写词语.
    for chars in CHARACTERS.values():
        for c in chars:
            for word in c.get("words", []):
                if len(word) < 2:
                    continue
                py = infer_word_pinyin(word)
                if py:
                    add_word(word, py)

    # Curated hint entries should also participate in homophone detection.
    for word in HOMOPHONE_HINTS:
        if word not in word_pinyins:
            py = infer_word_pinyin(word)
            if py:
                add_word(word, py)

    by_pinyin: dict[str, set[str]] = {}
    for word, pinyins in word_pinyins.items():
        for py in pinyins:
            by_pinyin.setdefault(py, set()).add(word)
    return by_pinyin


def _build_multi_pinyin():
    """Detect characters that have genuinely different pronunciations across the data."""
    tone_map = {
        "ā": "a", "á": "a", "ǎ": "a", "à": "a",
        "ē": "e", "é": "e", "ě": "e", "è": "e",
        "ī": "i", "í": "i", "ǐ": "i", "ì": "i",
        "ō": "o", "ó": "o", "ǒ": "o", "ò": "o",
        "ū": "u", "ú": "u", "ǔ": "u", "ù": "u",
        "ǖ": "ü", "ǘ": "ü", "ǚ": "ü", "ǜ": "ü",
    }

    def strip_tones(p):
        return "".join(tone_map.get(c, c) for c in p.lower())

    def has_tone_mark(p):
        return any(c in tone_map for c in p)

    # Collect all pinyins per character
    char_pinyins: dict[str, set[str]] = {}
    for grade, chars in CHARACTERS.items():
        for c in chars:
            char_pinyins.setdefault(c["char"], set()).add(c["pinyin"])
    for grade, words in WORDS.items():
        for w in words:
            syllables = w["pinyin"].split()
            if len(w["word"]) == len(syllables):
                for ch, py in zip(w["word"], syllables):
                    char_pinyins.setdefault(ch, set()).add(py)

    # Filter to true multi-pronunciation (different base syllables or multiple toned variants)
    for ch, pys in char_pinyins.items():
        if len(pys) < 2:
            continue
        bases = {strip_tones(p) for p in pys}
        if len(bases) > 1:
            MULTI_PINYIN[ch] = pys
            continue
        toned = [p for p in pys if has_tone_mark(p)]
        if len(toned) > 1:
            MULTI_PINYIN[ch] = pys


_build_multi_pinyin()

# Merge curated examples into MULTI_PINYIN so every common primary-school
# 多音字 is flagged as polyphonic even when our WORDS data only happens to
# include one of its readings.
for _ch, _readings in MULTI_PINYIN_EXAMPLES.items():
    existing = MULTI_PINYIN.get(_ch, set())
    existing.update(_readings.keys())
    if len(existing) >= 2:
        MULTI_PINYIN[_ch] = existing


# --- Toned-variant index (for synthesizing multi-char pinyin distractors) ---
# base toneless syllable -> {toned pinyin forms actually seen in our corpus}.
# Lets us build plausible wrong-tone distractors like huā -> huá.
PINYIN_VARIANTS_BY_BASE: dict[str, set[str]] = {}


def _build_pinyin_variants():
    _tone_flat = {
        "ā": "a", "á": "a", "ǎ": "a", "à": "a",
        "ē": "e", "é": "e", "ě": "e", "è": "e",
        "ī": "i", "í": "i", "ǐ": "i", "ì": "i",
        "ō": "o", "ó": "o", "ǒ": "o", "ò": "o",
        "ū": "u", "ú": "u", "ǔ": "u", "ù": "u",
        "ǖ": "ü", "ǘ": "ü", "ǚ": "ü", "ǜ": "ü",
    }
    def base(p):
        return "".join(_tone_flat.get(c, c) for c in p.lower())

    def add(py):
        if not py:
            return
        PINYIN_VARIANTS_BY_BASE.setdefault(base(py), set()).add(py)

    for chars in CHARACTERS.values():
        for c in chars:
            add(c["pinyin"])
    for words in WORDS.values():
        for w in words:
            for syl in w["pinyin"].split():
                add(syl)
    for readings in MULTI_PINYIN_EXAMPLES.values():
        for py in readings:
            add(py)


_build_pinyin_variants()


_PINYIN_TONE_MAP = {
    "ā": "a", "á": "a", "ǎ": "a", "à": "a",
    "ē": "e", "é": "e", "ě": "e", "è": "e",
    "ī": "i", "í": "i", "ǐ": "i", "ì": "i",
    "ō": "o", "ó": "o", "ǒ": "o", "ò": "o",
    "ū": "u", "ú": "u", "ǔ": "u", "ù": "u",
    "ǖ": "ü", "ǘ": "ü", "ǚ": "ü", "ǜ": "ü",
}


def _pinyin_base(pinyin: str) -> str:
    return "".join(_PINYIN_TONE_MAP.get(c, c) for c in _string_value(pinyin).lower())


def _pinyin_has_tone(pinyin: str) -> bool:
    return any(c in _PINYIN_TONE_MAP for c in _string_value(pinyin))


def _syllable_matches_char_reading(word_syllable: str, char: str, target_pinyin: str) -> bool:
    if word_syllable == target_pinyin:
        return True
    # Some words use neutral tone for a character whose textbook single-char
    # reading is toned, e.g. 困难 = kùn nan but 难 is nán. Treat that as the
    # same reading only when the neutral form is not itself a separate reading.
    if (
        word_syllable
        and not _pinyin_has_tone(word_syllable)
        and _pinyin_base(word_syllable) == _pinyin_base(target_pinyin)
        and word_syllable not in MULTI_PINYIN_EXAMPLES.get(char, {})
    ):
        return True
    return False


@lru_cache(maxsize=1)
def _known_pinyins_by_word() -> dict[str, set[str]]:
    by_word: dict[str, set[str]] = {}
    for ws in WORDS.values():
        for w in ws:
            word = _string_value(w.get("word"))
            pinyin = _string_value(w.get("pinyin"))
            if word and pinyin:
                by_word.setdefault(word, set()).add(pinyin)
    return by_word


def _word_has_char_reading(word: str, word_pinyin: str, char: str, pinyin: str) -> bool:
    syllables = _string_value(word_pinyin).split()
    if len(word) != len(syllables):
        return False
    return any(ch == char and _syllable_matches_char_reading(py, char, pinyin) for ch, py in zip(word, syllables))


def _known_word_has_char_reading(word: str, char: str, pinyin: str):
    """Return True/False from known word data, or None when the word is unknown."""
    known_pinyins = _known_pinyins_by_word().get(word, set())
    if not known_pinyins:
        return None
    return any(_word_has_char_reading(word, py, char, pinyin) for py in known_pinyins)


def _select_context_hint_piece(char: str, pinyin: str, hint: str) -> str:
    """Keep one context piece for this exact polyphonic reading."""
    hint = _string_value(hint)
    if not hint:
        return ""
    leading = re.split(r"[，,；;。！？!?（(]", hint, maxsplit=1)[0].strip()
    candidates = [p.strip() for p in re.split(r"[、/／]", leading) if p.strip()] or [leading or hint]
    unknown_candidates = []
    for candidate in candidates:
        if char not in candidate:
            continue
        known_match = _known_word_has_char_reading(candidate, char, pinyin)
        if known_match is True:
            return candidate
        if known_match is None:
            unknown_candidates.append(candidate)
    if unknown_candidates:
        return unknown_candidates[0]
    for candidate in candidates:
        if char in candidate:
            return candidate
    return candidates[0] if candidates else hint


# --- 形近字 (visually similar characters) lookup ---
# Hand-curated groups of characters that primary-school students easily confuse
# because they share a radical / component or have very similar structure.
# Each string is a group where every char is 形近 to every other in that group.
# Extend this list as needed; 3000+ chars would ideally come from an IDS
# decomposition database, but a curated list covers the most common confusions.
_SHAPE_GROUPS = [
    "己已巳", "未末", "土士", "干于", "人入八", "大太天夫犬",
    "白百", "日曰目", "木本末禾术", "月用", "田由甲申电",
    "千干午牛", "刀力", "手毛", "小少", "心必", "水永",
    "问闻间", "休体", "玩完元园", "青清请情晴睛蜻",
    "跟根很恨银", "吸级极", "圆园圈", "住往", "买卖",
    "找我戏", "比北", "东车乐", "去云丢", "先洗",
    "跑泡抱炮饱袍", "码妈吗骂蚂", "江红工功攻",
    "球求", "衣农", "到倒", "办为", "中忠钟种",
    "爬抓瓜", "处外", "乌鸟岛", "牙与", "巴吧把爸爬",
    "主注住往", "方放访纺", "请情晴睛", "晴情请清",
    "看着", "在再", "从人", "几儿", "又叉",
    "勺匀均", "人从众", "口吕品", "木林森", "水淼",
    "火炎焱", "日昌晶", "夕多", "土圭", "石磊",
    "他她它", "吃乞", "今令冷", "向响", "贝贯",
    "竹笨", "书输", "米粉", "羊洋样", "草早",
    "花化", "鸡鸭", "苗描猫瞄", "睛晴情请清静",
    "跟银狠恨很", "银跟根", "忘望", "吃汔",
    "睡垂", "办为万", "字学", "孩该",
    "汗汉", "快块", "坐座", "朋明", "阳阴",
    "做作", "找钱", "饭板", "妈奶", "弟第",
    "桃跳", "请情", "园圆", "冷今令",
    "包饱抱跑", "青情请清晴睛", "工红空江",
    "每海梅", "可河何", "广床", "开井",
    "公松", "云会", "夕岁", "力另男",
    "是题", "分盆", "半伴", "羊美",
    "会合", "京就", "同洞", "相想",
    "旦早", "也地他", "真直", "自白",
    "且具直", "首道", "安案",
]

SIMILAR_SHAPE: dict[str, set[str]] = {}
for _g in _SHAPE_GROUPS:
    for _ch in _g:
        SIMILAR_SHAPE.setdefault(_ch, set()).update(c for c in _g if c != _ch)


# --- Pinyin initial (声母) / final (韵母) parsing ---
_PINYIN_INITIALS_2 = ("zh", "ch", "sh")
_PINYIN_INITIALS_1 = set("bpmfdtnlgkhjqxrzcsyw")


def _pinyin_initial(pinyin_str: str) -> str:
    """Return the initial consonant (声母) of the first syllable, toneless."""
    base = _strip_tone(pinyin_str or "").strip().lower().split(" ")[0] if pinyin_str else ""
    if not base:
        return ""
    for d in _PINYIN_INITIALS_2:
        if base.startswith(d):
            return d
    if base[0] in _PINYIN_INITIALS_1:
        return base[0]
    return ""


def _pinyin_final(pinyin_str: str) -> str:
    """Return the final (韵母) of the first syllable, toneless."""
    base = _strip_tone(pinyin_str or "").strip().lower().split(" ")[0] if pinyin_str else ""
    initial = _pinyin_initial(pinyin_str)
    return base[len(initial):] if base else ""


def _find_context_word(char: str, pinyin: str, grade: str, lesson_num: int) -> str:
    """Find a context hint for a polyphonic character reading.

    The hint must do two things: confirm the exact pinyin being asked, and
    convey what that reading *means* so the student can tell it apart from
    the char's other readings. A bare lesson word ("行走") does neither —
    the student can't derive the meaning without already knowing the
    reading. So when we have a curated gloss for this (char, pinyin), that
    wins. Only for polyphonic chars we don't have curated data for do we
    fall back to searching lesson / grade / CHARACTERS for a matching
    word.

    Search order:
      1) MULTI_PINYIN_EXAMPLES — curated word + gloss per reading
      2) current lesson 词语 (matching pinyin)
      3) current lesson 识字 multi-char entries (matching pinyin)
      4) WORDS[grade] — grade-level 词语
      5) WORDS across all other grades
      6) CHARACTERS[grade]["words"] — only if pinyin matches
    """
    # 1. Curated hint wins — it's the only source with a disambiguating gloss.
    ex = MULTI_PINYIN_EXAMPLES.get(char, {}).get(pinyin, "")
    if ex:
        return _select_context_hint_piece(char, pinyin, ex)

    lesson_data = HOMEWORK_LESSONS.get(grade, {}).get(lesson_num, {})

    # 2. Current lesson 词语
    for entry in lesson_data.get("词语", []):
        if _word_has_char_reading(entry["word"], entry["pinyin"], char, pinyin):
            return entry["word"]

    # 3. Current lesson 识字 (multi-char only)
    for entry in lesson_data.get("识字", []):
        if len(entry["word"]) >= 2 and _word_has_char_reading(entry["word"], entry["pinyin"], char, pinyin):
            return entry["word"]

    # 4. Current grade's WORDS — multi-char only (skip 识字表 single chars)
    for w in WORDS.get(grade, []):
        if len(w["word"]) >= 2 and _word_has_char_reading(w["word"], w["pinyin"], char, pinyin):
            return w["word"]

    # 5. Multi-char WORDS across all other grades
    for g, ws in WORDS.items():
        if g == grade:
            continue
        for w in ws:
            if len(w["word"]) >= 2 and _word_has_char_reading(w["word"], w["pinyin"], char, pinyin):
                return w["word"]

    # 6. CHARACTERS example words — only if the pinyin matches in our data.
    # (The `words` list on a CHARACTERS entry is tied to that entry's single
    # pinyin, so only return it when the question's pinyin matches that
    # canonical reading.)
    for c in CHARACTERS.get(grade, []):
        if c["char"] == char and c["pinyin"] == pinyin and c.get("words"):
            for word in c["words"]:
                if _known_word_has_char_reading(word, char, pinyin) is True:
                    return word

    return ""


def _char_word_examples(char: str, pinyin: str, grade: str) -> list[str]:
    """Return real example words for a single recognition character."""
    if not char or len(char) != 1:
        return []

    def _match_in_word(word: str, word_pinyin: str) -> bool:
        return _word_has_char_reading(word, word_pinyin or "", char, pinyin)

    def _verified_character_words(words: list[str]) -> list[str]:
        verified = []
        for word in words or []:
            known_match = _known_word_has_char_reading(word, char, pinyin)
            if char in MULTI_PINYIN:
                if known_match is True:
                    verified.append(word)
            elif known_match is not False:
                verified.append(word)
        return verified

    examples = []

    def _add_matching_words(words):
        for w in words:
            word = w.get("word", "")
            if len(word) >= 2 and _match_in_word(word, w.get("pinyin", "")) and word not in examples:
                examples.append(word)
            if len(examples) >= 2:
                return True
        return False

    if _add_matching_words(WORDS.get(grade, [])):
        return examples
    for g, ws in WORDS.items():
        if g != grade and _add_matching_words(ws):
            return examples
    if examples:
        return examples

    grade_chars = CHARACTERS.get(grade, [])
    for c in grade_chars:
        if c.get("char") == char and c.get("pinyin") == pinyin and c.get("words"):
            verified = _verified_character_words(c.get("words", []))
            if verified:
                return verified
    for chars in CHARACTERS.values():
        for c in chars:
            if c.get("char") == char and c.get("pinyin") == pinyin and c.get("words"):
                verified = _verified_character_words(c.get("words", []))
                if verified:
                    return verified
    if char in MULTI_PINYIN:
        return []
    for c in grade_chars:
        if c.get("char") == char and c.get("words"):
            return c.get("words", [])
    for chars in CHARACTERS.values():
        for c in chars:
            if c.get("char") == char and c.get("words"):
                return c.get("words", [])
    for w in WORDS.get(grade, []):
        word = w.get("word", "")
        if len(word) >= 2 and char in word:
            examples.append(word)
        if len(examples) >= 2:
            return examples
    for ws in WORDS.values():
        for w in ws:
            word = w.get("word", "")
            if len(word) >= 2 and char in word and word not in examples:
                examples.append(word)
            if len(examples) >= 2:
                return examples
    if examples:
        return examples
    return []


def _recognition_word_hint(text: str, pinyin: str, grade: str, existing: str = "") -> str:
    """Normalize recognition hints so a bare character is never shown as 组词."""
    text = _string_value(text)
    existing = _string_value(existing)
    if len(text) != 1:
        return ""
    if text in MULTI_PINYIN:
        context = _find_context_word(text, pinyin, grade, 0)
        if context:
            return context
    if existing and existing != text:
        return existing
    return "、".join(_char_word_examples(text, pinyin, grade))


def _add_recognition_context(payload: dict, text: str, pinyin: str, grade: str,
                             lesson_num: int = 0, existing: str = "") -> dict:
    """Mark polyphonic recognition questions and attach the visible context."""
    text = _string_value(text)
    pinyin = _string_value(pinyin)
    grade = _string_value(grade)
    if len(text) == 1 and text in MULTI_PINYIN:
        payload["is_polyphonic"] = True
        context = _find_context_word(text, pinyin, grade, lesson_num)
        if not context:
            existing = _string_value(existing)
            context = _select_context_hint_piece(text, pinyin, existing)
            if context == text:
                context = ""
        if context:
            payload["context_word"] = context
    return payload


def _add_dictation_homophone_hint(payload: dict, word: str, pinyin: str) -> dict:
    """Attach meaning hints for same-pinyin writing words."""
    if _pinyin_has_other_word(pinyin, word):
        hint = HOMOPHONE_HINTS.get(word)
        if hint:
            payload["homophone_hint"] = hint
    return payload


def find_next_lesson_across_grades(current_grade, current_lesson, content_key):
    """Find the next lesson with content, advancing to next grade if needed.
    Returns (grade, lesson_num) or (None, None) if all exhausted."""
    lessons = HOMEWORK_LESSONS.get(current_grade, {})
    total = len(lessons)
    # Search in current grade first
    for ln in range(current_lesson, total + 1):
        if lessons.get(ln, {}).get(content_key):
            return current_grade, ln
    # Current grade exhausted, try next grades
    idx = GRADE_ORDER.index(current_grade) if current_grade in GRADE_ORDER else -1
    for gi in range(idx + 1, len(GRADE_ORDER)):
        next_grade = GRADE_ORDER[gi]
        next_lessons = HOMEWORK_LESSONS.get(next_grade, {})
        for ln in range(1, len(next_lessons) + 1):
            if next_lessons.get(ln, {}).get(content_key):
                return next_grade, ln
    return None, None


def grade_short_name(grade):
    """Convert '一年级上' to '一上'."""
    if not grade:
        return ""
    return grade[0] + grade[-1]


def lesson_counts_by_grade():
    """Return the parsed homework lesson count for each available book."""
    return {grade: len(HOMEWORK_LESSONS.get(grade, {})) for grade in CHARACTERS.keys()}


# --- 分册复习 (per-book review) support ---
# Each book is split into 7 daily portions. The split is deterministic per
# grade (seeded by grade name) so all students get the same day-N content
# and it stays stable across restarts.
BOOK_REVIEW_DAYS = 7
BOOK_REVIEW_COMPLETE_DAY = BOOK_REVIEW_DAYS + 1
_BOOK_REVIEW_CACHE: dict = {}


def _split_even(lst, n):
    """Split lst into n contiguous chunks whose sizes differ by at most 1."""
    if n <= 0:
        return []
    if not lst:
        return [[] for _ in range(n)]
    size, rem = divmod(len(lst), n)
    out = []
    i = 0
    for k in range(n):
        s = size + (1 if k < rem else 0)
        out.append(lst[i:i + s])
        i += s
    return out


def get_book_review_split(grade):
    """Return {'recognition': [[day1],[day2],...,[day7]],
               'writing':     [[day1],...,[day7]]} for the given book.

    - recognition pool = 识字表 single chars + 写字表 whole words (Q1=A)
    - writing pool     = 写字表 whole words (only used in 看拼音写字)
    Each entry is a dict {'word': str, 'pinyin': str}.
    Deterministic shuffle so every student sees the same day-N slice.
    """
    if grade in _BOOK_REVIEW_CACHE:
        return _BOOK_REVIEW_CACHE[grade]

    chars = CHARACTERS.get(grade, []) or []
    words = WORDS.get(grade, []) or []

    recognition_pool = [
        {"word": c["char"], "pinyin": c["pinyin"]} for c in chars
    ] + [
        {"word": w["word"], "pinyin": w["pinyin"]} for w in words
    ]
    # 看拼音写词语 must be multi-character only — single hanzi are ambiguous
    # when dictated (many homophones), so restrict to 2+ char 词语 only.
    writing_pool = [
        {"word": w["word"], "pinyin": w["pinyin"]}
        for w in words if len(w["word"]) >= 2
    ]

    # Deterministic shuffle keyed on grade name
    random.Random(f"book_review::rec::{grade}").shuffle(recognition_pool)
    random.Random(f"book_review::wrt::{grade}").shuffle(writing_pool)

    result = {
        "recognition": _split_even(recognition_pool, BOOK_REVIEW_DAYS),
        "writing": _split_even(writing_pool, BOOK_REVIEW_DAYS),
    }
    _BOOK_REVIEW_CACHE[grade] = result
    return result


def find_next_book_review_day(grade, current_day, hw_type):
    """Find the next non-empty book-review day for this grade/type."""
    key = "recognition" if hw_type == "recognition" else "writing"
    split = get_book_review_split(grade).get(key, [])
    for day in range(current_day + 1, BOOK_REVIEW_DAYS + 1):
        if day - 1 < len(split) and split[day - 1]:
            return day
    return None


def _book_review_last_day(grade, hw_type):
    key = "recognition" if hw_type == "recognition" else "writing"
    split = get_book_review_split(grade).get(key, [])
    for idx in range(min(len(split), BOOK_REVIEW_DAYS) - 1, -1, -1):
        if split[idx]:
            return idx + 1
    return 0


def _book_review_day_has_content(grade, hw_type, day):
    key = "recognition" if hw_type == "recognition" else "writing"
    split = get_book_review_split(grade).get(key, [])
    return 1 <= day <= BOOK_REVIEW_DAYS and day - 1 < len(split) and bool(split[day - 1])


def _book_review_type_completed(grade, hw_type, lesson_value):
    last_day = _book_review_last_day(grade, hw_type)
    if last_day <= 0:
        return True
    try:
        lesson_value = int(lesson_value)
    except (TypeError, ValueError):
        lesson_value = 1
    return lesson_value > last_day


def _book_review_plan_completed(plan):
    grade = plan["grade"]
    return (
        _book_review_type_completed(grade, "recognition", plan["recognition_lesson"])
        and _book_review_type_completed(grade, "writing", plan["writing_lesson"])
    )


def _book_review_type_completed_by_history(db, user_id, grade, hw_type):
    last_day = _book_review_last_day(grade, hw_type)
    if last_day <= 0:
        return True
    row = db.execute(
        """SELECT id FROM daily_assignments
           WHERE user_id = %s AND mode = 'book_review' AND type = %s
             AND grade = %s AND lesson_num = %s AND status = 'completed'
           LIMIT 1""",
        (user_id, hw_type, grade, last_day),
    ).fetchone()
    return row is not None


def _book_review_assignment_stale_after_completion(db, user_id, assignment):
    """Return True for pending review assignments from a finished pass."""
    grade = assignment["grade"]
    hw_type = assignment["type"]
    last_day = _book_review_last_day(grade, hw_type)
    if last_day <= 0:
        return True
    try:
        assignment_day = int(assignment["lesson_num"])
    except (TypeError, ValueError):
        assignment_day = 0

    plan = db.execute(
        """SELECT * FROM homework_plans
           WHERE user_id = %s AND active = 1 AND mode = 'book_review'
           ORDER BY id DESC LIMIT 1""",
        (user_id,),
    ).fetchone()
    if plan:
        day_col = "recognition_lesson" if hw_type == "recognition" else "writing_lesson"
        try:
            plan_day = int(plan[day_col])
        except (TypeError, ValueError):
            plan_day = 1
        if _book_review_type_completed(grade, hw_type, plan_day):
            return True
        # After a restart, old pending day-7 rows must not remain playable.
        if assignment_day != plan_day:
            return True
        if plan_day < last_day:
            return False

    return assignment_day >= last_day and _book_review_type_completed_by_history(
        db, user_id, grade, hw_type
    )


def _sync_book_review_plan_completion(db, plan, commit=False):
    """Mark a book-review plan complete once its last day was completed.

    Older plans used to stay on day 7 forever. This sync step repairs those
    plans from assignment history and removes duplicated pending final-day
    work so it cannot be used to farm coin streaks.
    """
    plan_mode = plan["mode"] if "mode" in plan.keys() else "by_lesson"
    if plan_mode != "book_review":
        return plan, False

    updated = dict(plan)
    changed = False
    for hw_type, day_col in [
        ("recognition", "recognition_lesson"),
        ("writing", "writing_lesson"),
    ]:
        last_day = _book_review_last_day(updated["grade"], hw_type)
        try:
            current_day = int(updated[day_col])
        except (TypeError, ValueError):
            current_day = 1
        if _book_review_type_completed(updated["grade"], hw_type, updated[day_col]):
            continue
        if last_day > 0 and current_day < last_day:
            continue
        if not _book_review_type_completed_by_history(db, updated["user_id"], updated["grade"], hw_type):
            continue
        updated[day_col] = BOOK_REVIEW_COMPLETE_DAY
        if last_day:
            db.execute(
                """DELETE FROM daily_assignments
                   WHERE user_id = %s AND mode = 'book_review' AND type = %s
                     AND grade = %s AND lesson_num = %s AND status = 'pending'""",
                (updated["user_id"], hw_type, updated["grade"], last_day),
            )
        changed = True

    if changed:
        db.execute(
            """UPDATE homework_plans
               SET recognition_lesson = %s, writing_lesson = %s
               WHERE id = %s""",
            (updated["recognition_lesson"], updated["writing_lesson"], updated["id"]),
        )
        if commit:
            db.commit()
    return updated, changed


DEFAULT_COIN_RULES = {
    "recognition": [
        {"streak": 15, "coins": 1},
        {"streak": 30, "coins": 3},
        {"streak": 45, "coins": 5},
    ],
    "writing": [
        {"streak": 5, "coins": 2},
        {"streak": 10, "coins": 10},
        {"streak": 20, "coins": 25},
    ],
}

COINS_PER_GAME_MINUTE = 2
DEFAULT_EXCHANGE_PACKAGES = [
    {"price": COINS_PER_GAME_MINUTE, "minutes": 1},
]

COIN_STREAK_LOOKBACK_BOOKS = 3
UNANSWERED_STREAK_GRACE_LIMIT = 0
COIN_INELIGIBLE_MESSAGE = "超过范围，不参与金币连击计算"
COIN_UNVERIFIED_MESSAGE = "无法确认作业范围，不参与金币连击计算"


def _get_coin_rules(db):
    row = db.execute("SELECT value FROM settings WHERE key = 'coin_rules'").fetchone()
    if row:
        try:
            return json.loads(row["value"])
        except (json.JSONDecodeError, TypeError):
            pass
    return DEFAULT_COIN_RULES


def _get_exchange_packages(db):
    pkgs = [dict(p) for p in DEFAULT_EXCHANGE_PACKAGES]
    for i, p in enumerate(pkgs):
        p["id"] = i + 1
        p["name"] = f"{p['minutes']}分钟游戏时间"
    return pkgs


def calc_streak_coins(streak, is_writing, db):
    """Calculate cumulative coins earned from streak milestones, cycling after max.

    E.g. recognition milestones [15→1, 30→3, 45→5]: one full cycle = 9 coins.
    Streak 60 = 1 full cycle (45) + partial (15) = 9 + 1 = 10 coins total.
    """
    rules = _get_coin_rules(db)
    milestones = rules.get("writing" if is_writing else "recognition", [])
    if not milestones:
        return 0
    max_streak = max(m["streak"] for m in milestones)
    coins_per_cycle = sum(m["coins"] for m in milestones)
    full_cycles = streak // max_streak if max_streak > 0 else 0
    remainder = streak % max_streak if max_streak > 0 else streak
    coins = full_cycles * coins_per_cycle
    for m in milestones:
        if remainder >= m["streak"]:
            coins += m["coins"]
    return coins


app = Flask(__name__)

# Custom JSON provider to handle PostgreSQL types (date, Decimal, etc.)
from flask.json.provider import DefaultJSONProvider

class CustomJSONProvider(DefaultJSONProvider):
    def default(self, o):
        if isinstance(o, (date, datetime)):
            return o.isoformat()
        if isinstance(o, Decimal):
            return int(o) if o == int(o) else float(o)
        return super().default(o)

app.json_provider_class = CustomJSONProvider
app.json = CustomJSONProvider(app)

_secret = os.environ.get("SECRET_KEY")
if not _secret:
    raise RuntimeError("SECRET_KEY environment variable must be set")
app.secret_key = _secret
app.config["SESSION_PERMANENT"] = True
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)
# Global request-body cap (largest legit body: the contact form's 5 MB image as
# base64). Werkzeug enforces it for chunked bodies too and answers 413.
app.config["MAX_CONTENT_LENGTH"] = 8 * 1024 * 1024

# Behind nginx, trust exactly one X-Forwarded-For hop so request.remote_addr
# (used by the IP rate limits) is the real client. Only enable this when a
# proxy that overwrites the header sits in front of the app.
if os.environ.get("TRUST_PROXY", "").strip() == "1":
    from werkzeug.middleware.proxy_fix import ProxyFix
    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1)

ADMIN_PASSWORD_HASH = os.environ.get("ADMIN_PASSWORD_HASH", "")
_legacy_admin_pw = os.environ.get("ADMIN_PASSWORD", "")
if not ADMIN_PASSWORD_HASH and not _legacy_admin_pw:
    raise RuntimeError("ADMIN_PASSWORD_HASH environment variable must be set")

DATABASE_URL = os.environ.get("DATABASE_URL", "postgresql://localhost/hanzi_db")

# --- SSH Tunnel ---
SSH_TUNNEL_HOST = os.environ.get("SSH_TUNNEL_HOST")
SSH_TUNNEL_USER = os.environ.get("SSH_TUNNEL_USER", "ubuntu")
SSH_TUNNEL_PORT = int(os.environ.get("SSH_TUNNEL_PORT", "22"))
SSH_KEY_PATH = os.environ.get("SSH_KEY_PATH")
ssh_tunnel_proc = None

if SSH_TUNNEL_HOST:
    # Pick a free local port
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        local_port = s.getsockname()[1]
    ssh_cmd = [
        "ssh", "-N", "-L",
        f"{local_port}:127.0.0.1:5432",
        "-p", str(SSH_TUNNEL_PORT),
        "-o", "StrictHostKeyChecking=accept-new",
        "-o", "ExitOnForwardFailure=yes",
    ]
    if SSH_KEY_PATH:
        ssh_cmd += ["-i", os.path.expanduser(SSH_KEY_PATH)]
    ssh_cmd.append(f"{SSH_TUNNEL_USER}@{SSH_TUNNEL_HOST}")
    ssh_tunnel_proc = subprocess.Popen(
        ssh_cmd,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    atexit.register(ssh_tunnel_proc.terminate)
    # Wait for tunnel to be ready
    import time
    for _ in range(30):
        if ssh_tunnel_proc.poll() is not None:
            err = ssh_tunnel_proc.stderr.read().decode()
            raise RuntimeError(f"SSH tunnel failed: {err}")
        try:
            with socket.create_connection(("127.0.0.1", local_port), timeout=1):
                break
        except OSError:
            time.sleep(0.5)
    else:
        ssh_tunnel_proc.terminate()
        raise RuntimeError("SSH tunnel timed out waiting for connection")
    DATABASE_URL = DATABASE_URL.replace(
        "localhost:5432", f"localhost:{local_port}"
    )


def get_db():
    if "db" not in g:
        g.db = psycopg.connect(DATABASE_URL, row_factory=dict_row)
    return g.db


@app.teardown_appcontext
def close_db(exc):
    db = g.pop("db", None)
    if db is not None:
        db.close()


# --- Security headers ---
@app.after_request
def set_security_headers(response):
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["X-XSS-Protection"] = "1; mode=block"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    if request.is_secure:
        response.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"
    return response


# --- JSON errors for /api/* ---
# API clients call `await res.json()`; an HTML error page makes that throw and
# leaves the UI stuck. Malformed bodies, wrong types and unexpected crashes on
# /api/ paths therefore always come back as JSON {"error": ...}.
from werkzeug.exceptions import HTTPException as _HTTPException  # noqa: E402

_API_ERROR_MESSAGES = {
    400: "请求数据格式错误",
    401: "未登录",
    403: "没有权限",
    404: "接口不存在",
    405: "请求方法不支持",
    413: "请求数据太大",
    415: "请求数据格式错误",
    429: "请求过于频繁，请稍后再试",
}


def _json_body() -> dict:
    """Request JSON object, or {} for a missing/malformed/non-object body."""
    data = request.get_json(force=True, silent=True)
    return data if isinstance(data, dict) else {}


@app.errorhandler(_HTTPException)
def _api_http_error(e):
    if not request.path.startswith("/api/") or (e.code or 500) < 400:
        return e
    code = e.code or 500
    msg = _API_ERROR_MESSAGES.get(code) or ("服务器出错了，请稍后再试" if code >= 500 else "请求无效")
    return jsonify({"error": msg}), code


@app.errorhandler(500)
def _api_internal_error(e):
    # Flask has already logged the original exception at this point.
    if not request.path.startswith("/api/"):
        return e
    return jsonify({"error": "服务器出错了，请稍后再试"}), 500


# --- CSRF protection ---
CSRF_SAFE_METHODS = frozenset(("GET", "HEAD", "OPTIONS"))

def _generate_csrf_token():
    if "_csrf_token" not in session:
        session["_csrf_token"] = os.urandom(32).hex()
    return session["_csrf_token"]

# Make csrf_token available in all templates
app.jinja_env.globals["csrf_token"] = _generate_csrf_token

@app.before_request
def csrf_protect():
    if request.method in CSRF_SAFE_METHODS:
        return
    # Skip CSRF for login/register (no session yet)
    CSRF_EXEMPT = ("/api/login", "/api/register", "/api/admin/login")
    if request.path in CSRF_EXEMPT:
        return
    # For JSON API requests, Content-Type: application/json is sufficient CSRF protection
    # (browsers don't send JSON cross-origin without CORS preflight)
    ct = request.content_type or ""
    if ct.startswith("application/json"):
        return
    token = request.headers.get("X-CSRF-Token")
    if not token and not ct.startswith("multipart/"):
        # Never parse (and spool to disk) a multipart body before the token
        # check: multipart posts must carry the header.
        token = request.form.get("_csrf_token")
    if not token or not _hmac.compare_digest(token, session.get("_csrf_token", "")):
        return jsonify({"error": "CSRF token missing or invalid"}), 403


# --- Rate limiting ---
_rate_limit_store: dict = {}  # key -> (count, window_start)

_RATE_LIMIT_MAX_KEYS = 20000


def _rate_limited(key: str, max_requests: int, window_seconds: int) -> bool:
    """Simple in-process rate limiter. Returns True if over limit."""
    now = datetime.now().timestamp()
    if len(_rate_limit_store) > _RATE_LIMIT_MAX_KEYS:
        # Prune stale windows so the dict cannot grow without bound.
        for k, (_c, start) in list(_rate_limit_store.items()):
            if now - start > 3600:
                _rate_limit_store.pop(k, None)
    entry = _rate_limit_store.get(key)
    if entry is None or now - entry[1] > window_seconds:
        _rate_limit_store[key] = (1, now)
        return False
    count, start = entry
    if count >= max_requests:
        return True
    _rate_limit_store[key] = (count + 1, start)
    return False


def _client_ip() -> str:
    """Client IP. Behind nginx set TRUST_PROXY=1 so ProxyFix fills this from
    X-Forwarded-For; otherwise every client would look like 127.0.0.1."""
    return request.remote_addr or "unknown"


def _rate_key(name: str) -> str:
    """Rate-limit key: the logged-in child (or parent session) when known,
    else the client IP."""
    uid = session.get("user_id")
    if uid:
        return f"{name}:u{uid}"
    puid = session.get("parent_user_id")
    if puid:
        return f"{name}:p{puid}"
    return f"{name}:ip{_client_ip()}"


def _failure_limited(key: str, max_failures: int, window_seconds: int) -> bool:
    """True when `key` already has max_failures recorded failures in the
    current window. Only _record_failure() counts, so successful requests
    never use up the bucket."""
    entry = _rate_limit_store.get(key)
    if entry is None:
        return False
    count, start = entry
    if datetime.now().timestamp() - start > window_seconds:
        return False
    return count >= max_failures


def _record_failure(key: str, window_seconds: int) -> None:
    _rate_limited(key, 1 << 30, window_seconds)


ADMIN_PW_MAX_FAILURES = 10
ADMIN_PW_WINDOW = 300


def _admin_password_buckets():
    """Failure buckets for admin-password checks. A logged-in child (the
    识别有误 correction) only fills its own buckets, never the admin login's."""
    uid = session.get("user_id")
    if uid and request.path != "/api/admin/login":
        return [(f"admin_pw:u{uid}", ADMIN_PW_MAX_FAILURES), (f"admin_pw_corr:{_client_ip()}", 3 * ADMIN_PW_MAX_FAILURES)]
    return [(f"admin_pw:{_client_ip()}", ADMIN_PW_MAX_FAILURES)]


def _admin_password_rate_limited() -> bool:
    """Shared limiter for every endpoint that checks the admin password.
    Counts failed checks only (see _admin_password_failed)."""
    return any(_failure_limited(k, n, ADMIN_PW_WINDOW) for k, n in _admin_password_buckets())


def _admin_password_failed() -> None:
    for key, _n in _admin_password_buckets():
        _record_failure(key, ADMIN_PW_WINDOW)


ADMIN_SESSION_SECONDS = 2 * 60 * 60


def _is_admin() -> bool:
    """Admin rights expire 2 hours after the admin password was entered, so an
    admin login on the child's tablet does not live in the 30-day cookie."""
    if not session.get("is_admin"):
        return False
    try:
        admin_at = float(session.get("admin_at") or 0)
    except (TypeError, ValueError):
        admin_at = 0
    if not admin_at or _time_mod.time() - admin_at > ADMIN_SESSION_SECONDS or admin_at > _time_mod.time() + 60:
        session.pop("is_admin", None)
        session.pop("admin_at", None)
        return False
    return True


MODE_LABELS = {
    "char_to_pinyin": "看字选拼音",
    "pinyin_to_char": "看拼音选字",
    "listen_to_char": "听音选字",
    "pinyin_typing": "给汉字注音",
    "dictation_handwrite": "看拼音写词语",
    "read_aloud": "看字读音",
}

HW_TYPE_LABELS = {"recognition": "认字", "writing": "写字"}


def _string_value(value) -> str:
    return "" if value is None else str(value)


def _wrong_item_payload(item, fallback_grade="", fallback_mode=""):
    """Normalize old and new wrong-item payloads into one immutable event shape."""
    item = item or {}
    mode = _string_value(item.get("mode") or fallback_mode)
    character = _string_value(item.get("character") or item.get("display_char"))
    pinyin = _string_value(item.get("pinyin") or item.get("display_pinyin"))
    question = _string_value(item.get("question"))
    correct_answer = _string_value(item.get("correct_answer") or item.get("answer"))
    user_answer = _string_value(item.get("user_answer") or item.get("userAnswer"))
    words = _string_value(item.get("words") or item.get("word_hint"))
    grade = _string_value(item.get("grade") or fallback_grade)

    if not character:
        if mode in ("pinyin_to_char", "listen_to_char", "dictation_handwrite"):
            character = correct_answer
        elif mode in ("char_to_pinyin", "pinyin_typing", "read_aloud"):
            character = question
    if not pinyin:
        if mode in ("char_to_pinyin", "pinyin_typing", "read_aloud"):
            pinyin = correct_answer
        else:
            pinyin = question
    if not question:
        question = pinyin if mode in ("pinyin_to_char", "dictation_handwrite") else character
    if not correct_answer:
        correct_answer = pinyin if mode in ("char_to_pinyin", "pinyin_typing", "read_aloud") else character
    if mode != "dictation_handwrite":
        words = _recognition_word_hint(character, pinyin, grade, words)

    return {
        "character": character,
        "pinyin": pinyin,
        "words": words,
        "grade": grade,
        "mode": mode,
        "question": question,
        "correct_answer": correct_answer,
        "user_answer": user_answer,
    }


def _source_label(source, grade="", mode="", assignment_type="", lesson_num=None, assignment_mode=""):
    if source == "homework":
        type_label = HW_TYPE_LABELS.get(assignment_type, "作业")
        unit = "天" if assignment_mode == "book_review" else "课"
        if lesson_num:
            return f"{grade_short_name(grade)}{type_label}作业 · 第{lesson_num}{unit}"
        return f"{grade_short_name(grade)}{type_label}作业"
    if source == "game":
        mode_label = MODE_LABELS.get(mode, mode)
        return f"自由练习 · {grade_short_name(grade)} · {mode_label}"
    if source == "wrong_answers":
        mode_label = MODE_LABELS.get(mode, mode)
        return f"既有错题记录 · {grade_short_name(grade)} · {mode_label}"
    return source or "未知来源"


def _insert_wrong_event(db, user_id, item, *, source, source_id=None, source_date=None,
                        source_label="", event_key=None, fallback_grade="",
                        fallback_mode="", created_at=None):
    payload = _wrong_item_payload(item, fallback_grade=fallback_grade, fallback_mode=fallback_mode)
    if not payload["character"] and not payload["question"]:
        return
    source_date = _string_value(source_date or _today_str())
    if isinstance(created_at, str):
        try:
            created_at = datetime.fromisoformat(created_at)
        except ValueError:
            created_at = None
    db.execute(
        """INSERT INTO wrong_answer_events
           (event_key, user_id, character, pinyin, words, grade, mode, source,
            source_id, source_date, source_label, question, correct_answer,
            user_answer, created_at)
           VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s,
                   COALESCE(%s, CURRENT_TIMESTAMP))
           ON CONFLICT (event_key) DO NOTHING""",
        (
            event_key,
            user_id,
            payload["character"],
            payload["pinyin"],
            payload["words"],
            payload["grade"],
            payload["mode"],
            source,
            source_id,
            source_date,
            source_label,
            payload["question"],
            payload["correct_answer"],
            payload["user_answer"],
            created_at,
        ),
    )


def _backfill_wrong_answer_events(db):
    """Backfill immutable wrong history from records we can still trace."""
    assignments = db.execute(
        """SELECT id, user_id, date, type, grade, lesson_num, mode, wrong_items,
                  completed_at, created_at
           FROM daily_assignments
           WHERE status = 'completed'
             AND wrong_items IS NOT NULL
             AND wrong_items != ''
             AND wrong_items != '[]'"""
    ).fetchall()
    for assignment in assignments:
        try:
            items = json.loads(assignment["wrong_items"])
        except Exception:
            items = []
        if not isinstance(items, list):
            continue
        source_label = _source_label(
            "homework",
            grade=assignment["grade"],
            assignment_type=assignment["type"],
            lesson_num=assignment["lesson_num"],
            assignment_mode=assignment["mode"],
        )
        created_at = assignment["completed_at"] or assignment["created_at"] or assignment["date"]
        for idx, item in enumerate(items):
            payload = _wrong_item_payload(item, fallback_grade=assignment["grade"])
            event_key = f"homework:{assignment['id']}:{idx}:{payload['character']}:{payload['mode']}"
            _insert_wrong_event(
                db,
                assignment["user_id"],
                item,
                source="homework",
                source_id=assignment["id"],
                source_date=assignment["date"],
                source_label=source_label,
                event_key=event_key,
                fallback_grade=assignment["grade"],
                created_at=created_at,
            )

    rows = db.execute(
        f"""SELECT id, user_id, character, pinyin, words, grade, mode, created_at,
                  {_local_date_sql('created_at')} AS local_date
           FROM wrong_answers"""
    ).fetchall()
    for row in rows:
        server_date = row["created_at"].date().isoformat() if hasattr(row["created_at"], "date") else str(row["created_at"])[:10]
        # Homework events use the APP_TZ date; older events used the server
        # date. Match either so a time-zone change cannot duplicate events.
        source_date = str(row["local_date"]) if row.get("local_date") else server_date
        exists = db.execute(
            """SELECT 1 FROM wrong_answer_events
               WHERE user_id = %s AND source_date IN (%s, %s)
                 AND character = %s AND mode = %s
               LIMIT 1""",
            (row["user_id"], source_date, server_date, row["character"], row["mode"]),
        ).fetchone()
        if exists:
            continue
        item = dict(row)
        _insert_wrong_event(
            db,
            row["user_id"],
            item,
            source="wrong_answers",
            source_id=row["id"],
            source_date=source_date,
            source_label=_source_label("wrong_answers", grade=row["grade"], mode=row["mode"]),
            event_key=f"wrong_answers:{row['id']}",
            fallback_grade=row["grade"],
            fallback_mode=row["mode"],
            created_at=row["created_at"],
        )


def _parse_exchange_minutes(details):
    match = re.search(r"兑换\s*(\d+)\s*分钟", details or "")
    if not match:
        match = re.search(r"(\d+)\s*分钟", details or "")
    return int(match.group(1)) if match else 0


def _backfill_exchange_records(db):
    rows = db.execute(
        """SELECT id, user_id, amount, details, created_at
           FROM coin_transactions
           WHERE source = 'shop' AND amount < 0
           ORDER BY id"""
    ).fetchall()
    for row in rows:
        minutes = _parse_exchange_minutes(row["details"])
        if minutes <= 0:
            continue
        created_at = row["created_at"]
        exchange_date = created_at.date().isoformat() if hasattr(created_at, "date") else str(created_at)[:10]
        db.execute(
            """INSERT INTO exchange_records
               (user_id, exchange_date, coins, minutes, source_transaction_id, created_at)
               VALUES (%s, %s, %s, %s, %s, %s)
               ON CONFLICT (source_transaction_id) DO NOTHING""",
            (row["user_id"], exchange_date, abs(row["amount"]), minutes, row["id"], created_at),
        )


def _seed_linky_game_usage_records(db):
    user = db.execute("SELECT id FROM users WHERE LOWER(username) = 'linky'").fetchone()
    if not user:
        return
    seeds = [
        ("2026-05-13", 100, "还罚款"),
        ("2026-05-13", 50, "玩"),
    ]
    for usage_date, minutes, purpose in seeds:
        exists = db.execute(
            """SELECT 1 FROM game_usage_records
               WHERE user_id = %s AND usage_date = %s AND minutes = %s AND purpose = %s
               LIMIT 1""",
            (user["id"], usage_date, minutes, purpose),
        ).fetchone()
        if exists:
            continue
        db.execute(
            """INSERT INTO game_usage_records (user_id, usage_date, minutes, purpose)
               VALUES (%s, %s, %s, %s)""",
            (user["id"], usage_date, minutes, purpose),
        )


def _backfill_exchange_usage_records(db):
    """Treat existing exchanges as immediately used once, with an undo trail."""
    rows = db.execute(
        """SELECT er.id, er.user_id, er.exchange_date, er.minutes, er.created_at
           FROM exchange_records er
           LEFT JOIN game_usage_records gur ON gur.source_exchange_id = er.id
           WHERE gur.id IS NULL
           ORDER BY er.id"""
    ).fetchall()
    for row in rows:
        if (row["minutes"] or 0) <= 0:
            continue
        inserted = db.execute(
            """INSERT INTO game_usage_records
                   (user_id, usage_date, minutes, purpose, source_exchange_id,
                    affects_balance, created_at)
               VALUES (%s, %s, %s, %s, %s, 1, %s)
               ON CONFLICT DO NOTHING
               RETURNING id""",
            (
                row["user_id"], row["exchange_date"], row["minutes"],
                "兑换后自动使用", row["id"], row["created_at"],
            ),
        ).fetchone()
        if inserted:
            db.execute(
                "UPDATE users SET game_minutes = GREATEST(game_minutes - %s, 0) WHERE id = %s",
                (row["minutes"], row["user_id"]),
            )


def _normalize_linky_game_minutes(db):
    """Policy change: Linky's exchanged game time has been consumed."""
    migration_key = "linky_game_minutes_normalized_2026_05_22"
    if db.execute("SELECT 1 FROM settings WHERE key = %s", (migration_key,)).fetchone():
        return
    db.execute("UPDATE users SET game_minutes = 0 WHERE LOWER(username) = 'linky'")
    db.execute(
        "INSERT INTO settings (key, value) VALUES (%s, '1') ON CONFLICT (key) DO NOTHING",
        (migration_key,),
    )


def init_db():
    db = psycopg.connect(DATABASE_URL, row_factory=dict_row)
    # Gunicorn boots multiple workers concurrently and each imports this
    # module, so without serialization the schema migrations and idempotent
    # backfills race and deadlock on wrong_answer_events row locks, crashing
    # every worker. A session-level advisory lock (released when this
    # connection closes at the end of init_db) makes workers run this
    # one at a time; the backfills are idempotent so the rest just no-op.
    db.execute("SELECT pg_advisory_lock(%s)", (873_421_905,))
    db.execute("""
        CREATE TABLE IF NOT EXISTS users (
            id SERIAL PRIMARY KEY,
            username TEXT UNIQUE NOT NULL,
            password_hash TEXT NOT NULL,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS scores (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            grade TEXT NOT NULL,
            mode TEXT NOT NULL,
            score INTEGER NOT NULL,
            combo_max INTEGER NOT NULL DEFAULT 0,
            total_questions INTEGER NOT NULL DEFAULT 0,
            correct_answers INTEGER NOT NULL DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS wrong_answers (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            character TEXT NOT NULL,
            pinyin TEXT NOT NULL,
            words TEXT NOT NULL,
            grade TEXT NOT NULL,
            mode TEXT NOT NULL,
            review_count INTEGER NOT NULL DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS wrong_answer_events (
            id SERIAL PRIMARY KEY,
            event_key TEXT UNIQUE,
            user_id INTEGER NOT NULL,
            character TEXT NOT NULL DEFAULT '',
            pinyin TEXT NOT NULL DEFAULT '',
            words TEXT NOT NULL DEFAULT '',
            grade TEXT NOT NULL DEFAULT '',
            mode TEXT NOT NULL DEFAULT '',
            source TEXT NOT NULL DEFAULT '',
            source_id INTEGER,
            source_date TEXT NOT NULL DEFAULT '',
            source_label TEXT NOT NULL DEFAULT '',
            question TEXT NOT NULL DEFAULT '',
            correct_answer TEXT NOT NULL DEFAULT '',
            user_answer TEXT NOT NULL DEFAULT '',
            review_count INTEGER NOT NULL DEFAULT 0,
            mastered INTEGER NOT NULL DEFAULT 0,
            mastered_at TIMESTAMP,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("CREATE INDEX IF NOT EXISTS idx_wrong_events_user_date ON wrong_answer_events(user_id, source_date)")
    db.execute("CREATE INDEX IF NOT EXISTS idx_wrong_events_source ON wrong_answer_events(source, source_id)")
    db.execute("""
        CREATE TABLE IF NOT EXISTS mastered_words (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            character TEXT NOT NULL,
            pinyin TEXT NOT NULL,
            words TEXT NOT NULL,
            grade TEXT NOT NULL,
            mode TEXT NOT NULL,
            review_count INTEGER NOT NULL DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            mastered_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS shop_items (
            id SERIAL PRIMARY KEY,
            name TEXT NOT NULL,
            description TEXT DEFAULT '',
            price INTEGER NOT NULL,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS purchases (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            item_id INTEGER NOT NULL,
            purchased_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id),
            FOREIGN KEY (item_id) REFERENCES shop_items(id)
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS homework_plans (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            grade TEXT NOT NULL,
            recognition_lesson INTEGER NOT NULL DEFAULT 1,
            writing_lesson INTEGER NOT NULL DEFAULT 1,
            recognition_grade TEXT NOT NULL DEFAULT '',
            writing_grade TEXT NOT NULL DEFAULT '',
            mode TEXT NOT NULL DEFAULT 'by_lesson',
            active INTEGER NOT NULL DEFAULT 1,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("""
        CREATE TABLE IF NOT EXISTS coin_transactions (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            amount INTEGER NOT NULL,
            source TEXT NOT NULL,
            mode TEXT NOT NULL DEFAULT '',
            grade TEXT NOT NULL DEFAULT '',
            details TEXT NOT NULL DEFAULT '',
            created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("CREATE INDEX IF NOT EXISTS idx_coin_tx_user_date ON coin_transactions(user_id, created_at)")
    db.execute("""
        CREATE TABLE IF NOT EXISTS exchange_records (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            exchange_date TEXT NOT NULL,
            coins INTEGER NOT NULL,
            minutes INTEGER NOT NULL,
            source_transaction_id INTEGER UNIQUE,
            created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("CREATE INDEX IF NOT EXISTS idx_exchange_records_user_date ON exchange_records(user_id, exchange_date)")
    db.execute("""
        CREATE TABLE IF NOT EXISTS game_usage_records (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            usage_date TEXT NOT NULL,
            minutes INTEGER NOT NULL,
            purpose TEXT NOT NULL DEFAULT '',
            source_exchange_id INTEGER UNIQUE,
            affects_balance INTEGER NOT NULL DEFAULT 0,
            voided_at TIMESTAMP,
            void_reason TEXT NOT NULL DEFAULT '',
            created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("CREATE INDEX IF NOT EXISTS idx_game_usage_user_date ON game_usage_records(user_id, usage_date)")
    # NOTE: idx_game_usage_exchange is created at the end of init_db(), after the
    # ALTER TABLE migrations that add source_exchange_id to pre-existing tables.
    db.execute("""
        CREATE TABLE IF NOT EXISTS contact_messages (
            id SERIAL PRIMARY KEY,
            user_id INTEGER,
            username TEXT NOT NULL DEFAULT '',
            reply_email TEXT NOT NULL DEFAULT '',
            subject TEXT NOT NULL DEFAULT '',
            message TEXT NOT NULL,
            email_sent INTEGER NOT NULL DEFAULT 0,
            email_error TEXT NOT NULL DEFAULT '',
            created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
        )
    """)
    db.execute("CREATE INDEX IF NOT EXISTS idx_contact_created ON contact_messages(created_at)")
    db.execute("""
        CREATE TABLE IF NOT EXISTS daily_assignments (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            date TEXT NOT NULL,
            type TEXT NOT NULL,
            grade TEXT NOT NULL,
            lesson_num INTEGER NOT NULL,
            mode TEXT NOT NULL DEFAULT 'by_lesson',
            status TEXT NOT NULL DEFAULT 'pending',
            total_questions INTEGER NOT NULL DEFAULT 0,
            correct_answers INTEGER NOT NULL DEFAULT 0,
            time_spent INTEGER NOT NULL DEFAULT 0,
            wrong_items TEXT NOT NULL DEFAULT '[]',
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            completed_at TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    # Migrate: add columns if missing
    def _col_exists(table, column):
        row = db.execute(
            "SELECT 1 FROM information_schema.columns WHERE table_name = %s AND column_name = %s",
            (table, column),
        ).fetchone()
        return row is not None

    if not _col_exists("scores", "total_questions"):
        db.execute("ALTER TABLE scores ADD COLUMN total_questions INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("scores", "correct_answers"):
        db.execute("ALTER TABLE scores ADD COLUMN correct_answers INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("wrong_answers", "review_count"):
        db.execute("ALTER TABLE wrong_answers ADD COLUMN review_count INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "coins"):
        db.execute("ALTER TABLE users ADD COLUMN coins INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "game_minutes"):
        db.execute("ALTER TABLE users ADD COLUMN game_minutes INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "recognition_streak"):
        db.execute("ALTER TABLE users ADD COLUMN recognition_streak INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "writing_streak"):
        db.execute("ALTER TABLE users ADD COLUMN writing_streak INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "recognition_coins_awarded"):
        db.execute("ALTER TABLE users ADD COLUMN recognition_coins_awarded INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "writing_coins_awarded"):
        db.execute("ALTER TABLE users ADD COLUMN writing_coins_awarded INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "recognition_unanswered_exits"):
        db.execute("ALTER TABLE users ADD COLUMN recognition_unanswered_exits INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("users", "writing_unanswered_exits"):
        db.execute("ALTER TABLE users ADD COLUMN writing_unanswered_exits INTEGER NOT NULL DEFAULT 0")
    # Parental control: each user can set a separate password that grants
    # a read+plan-edit session scoped to just that user's data.
    if not _col_exists("users", "parent_password_hash"):
        db.execute("ALTER TABLE users ADD COLUMN parent_password_hash TEXT NOT NULL DEFAULT ''")
    # Recovery email for password reset codes.
    if not _col_exists("users", "email"):
        db.execute("ALTER TABLE users ADD COLUMN email TEXT NOT NULL DEFAULT ''")
    db.execute("""
        CREATE TABLE IF NOT EXISTS password_reset_codes (
            id SERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            target TEXT NOT NULL,
            code_hash TEXT NOT NULL,
            expires_at TIMESTAMP NOT NULL,
            used INTEGER NOT NULL DEFAULT 0,
            created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    # Migrate daily_assignments: add saved_progress for resume support
    if not _col_exists("daily_assignments", "saved_progress"):
        db.execute("ALTER TABLE daily_assignments ADD COLUMN saved_progress TEXT NOT NULL DEFAULT ''")
    # Migrate homework_plans: add separate grade tracking per type
    if not _col_exists("homework_plans", "recognition_grade"):
        db.execute("ALTER TABLE homework_plans ADD COLUMN recognition_grade TEXT NOT NULL DEFAULT ''")
        db.execute("ALTER TABLE homework_plans ADD COLUMN writing_grade TEXT NOT NULL DEFAULT ''")
        # Backfill: copy existing grade to both recognition_grade and writing_grade
        db.execute("UPDATE homework_plans SET recognition_grade = grade, writing_grade = grade")
    # Migrate: add mode column for 分册复习 (book review) plans
    if not _col_exists("homework_plans", "mode"):
        db.execute("ALTER TABLE homework_plans ADD COLUMN mode TEXT NOT NULL DEFAULT 'by_lesson'")
    if not _col_exists("daily_assignments", "mode"):
        db.execute("ALTER TABLE daily_assignments ADD COLUMN mode TEXT NOT NULL DEFAULT 'by_lesson'")
    if not _col_exists("wrong_answer_events", "review_count"):
        db.execute("ALTER TABLE wrong_answer_events ADD COLUMN review_count INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("wrong_answer_events", "mastered"):
        db.execute("ALTER TABLE wrong_answer_events ADD COLUMN mastered INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("wrong_answer_events", "mastered_at"):
        db.execute("ALTER TABLE wrong_answer_events ADD COLUMN mastered_at TIMESTAMP")
    # Review mastery counts at most one correct review per app-local day.
    db.execute("ALTER TABLE wrong_answer_events ADD COLUMN IF NOT EXISTS last_reviewed_on DATE")
    if not _col_exists("contact_messages", "image_name"):
        db.execute("ALTER TABLE contact_messages ADD COLUMN image_name TEXT NOT NULL DEFAULT ''")
    if not _col_exists("contact_messages", "image_mime"):
        db.execute("ALTER TABLE contact_messages ADD COLUMN image_mime TEXT NOT NULL DEFAULT ''")
    if not _col_exists("contact_messages", "image_data"):
        db.execute("ALTER TABLE contact_messages ADD COLUMN image_data TEXT NOT NULL DEFAULT ''")
    if not _col_exists("game_usage_records", "source_exchange_id"):
        db.execute("ALTER TABLE game_usage_records ADD COLUMN source_exchange_id INTEGER")
    if not _col_exists("game_usage_records", "affects_balance"):
        db.execute("ALTER TABLE game_usage_records ADD COLUMN affects_balance INTEGER NOT NULL DEFAULT 0")
    if not _col_exists("game_usage_records", "voided_at"):
        db.execute("ALTER TABLE game_usage_records ADD COLUMN voided_at TIMESTAMP")
    if not _col_exists("game_usage_records", "void_reason"):
        db.execute("ALTER TABLE game_usage_records ADD COLUMN void_reason TEXT NOT NULL DEFAULT ''")
    db.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_game_usage_exchange ON game_usage_records(source_exchange_id) WHERE source_exchange_id IS NOT NULL")
    # Server-issued question attempts: every counted answer must settle one
    # of these rows exactly once (anti-replay, anti-race, server judging).
    db.execute("""
        CREATE TABLE IF NOT EXISTS question_attempts (
            id BIGSERIAL PRIMARY KEY,
            user_id INTEGER NOT NULL,
            created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
            answered_at TIMESTAMPTZ,
            source TEXT NOT NULL DEFAULT 'game',
            assignment_id INTEGER,
            question_index INTEGER,
            grade TEXT NOT NULL DEFAULT '',
            mode TEXT NOT NULL DEFAULT '',
            streak_type TEXT NOT NULL DEFAULT 'recognition',
            item_key TEXT NOT NULL DEFAULT '',
            expected JSONB,
            status TEXT NOT NULL DEFAULT 'issued',
            user_answer TEXT,
            client_correct BOOLEAN,
            server_correct BOOLEAN,
            coin_eligible BOOLEAN,
            streak_effect TEXT,
            streak_before INTEGER,
            streak_after INTEGER,
            awarded_before INTEGER,
            note TEXT,
            corrected BOOLEAN NOT NULL DEFAULT FALSE,
            meta JSONB NOT NULL DEFAULT '{}'::jsonb,
            FOREIGN KEY (user_id) REFERENCES users(id)
        )
    """)
    db.execute("ALTER TABLE question_attempts ADD COLUMN IF NOT EXISTS meta JSONB NOT NULL DEFAULT '{}'::jsonb")
    # 看字读音: server-side ASR tries per attempt (never kept in the cookie session).
    db.execute("ALTER TABLE question_attempts ADD COLUMN IF NOT EXISTS asr_tries INTEGER NOT NULL DEFAULT 0")
    db.execute("ALTER TABLE question_attempts ADD COLUMN IF NOT EXISTS asr_log JSONB NOT NULL DEFAULT '[]'::jsonb")
    db.execute("CREATE INDEX IF NOT EXISTS idx_qa_user_issued ON question_attempts(user_id) WHERE status = 'issued'")
    db.execute("CREATE INDEX IF NOT EXISTS idx_qa_user_item ON question_attempts(user_id, streak_type, item_key, answered_at)")
    db.execute("CREATE INDEX IF NOT EXISTS idx_qa_assignment ON question_attempts(assignment_id)")
    # Free-play/preview/review attempts that were never answered are useless
    # after a few days; homework attempts live as long as their assignment.
    db.execute(
        """DELETE FROM question_attempts
           WHERE status = 'issued' AND source IN ('game', 'preview', 'review')
             AND created_at < now() - interval '3 days'"""
    )
    _backfill_wrong_answer_events(db)
    _backfill_exchange_records(db)
    _seed_linky_game_usage_records(db)
    _backfill_exchange_usage_records(db)
    _normalize_linky_game_minutes(db)
    db.commit()
    db.close()


def hash_password(password, salt=None):
    """Hash a password using bcrypt. The salt parameter is ignored (bcrypt manages its own)."""
    return bcrypt.hashpw(password.encode(), bcrypt.gensalt()).decode()


def verify_password(password, stored):
    """Verify a password against a stored hash. Supports both bcrypt and legacy SHA-256 hashes."""
    if stored.startswith("$2b$") or stored.startswith("$2a$"):
        return bcrypt.checkpw(password.encode(), stored.encode())
    # Legacy SHA-256 format: salt:hash
    if ":" in stored:
        salt, hashed = stored.split(":", 1)
        return hashlib.sha256((salt + password).encode()).hexdigest() == hashed
    return False


def _migrate_password_if_needed(db, user_id, password, stored):
    """Re-hash a legacy SHA-256 password to bcrypt after successful verification."""
    if stored.startswith("$2b$") or stored.startswith("$2a$"):
        return
    new_hash = hash_password(password)
    db.execute("UPDATE users SET password_hash = %s WHERE id = %s", (new_hash, user_id))


init_db()


def _strip_tone(pinyin: str) -> str:
    """Remove tone marks for grouping similar-sounding syllables."""
    tone_map = {
        "ā": "a", "á": "a", "ǎ": "a", "à": "a",
        "ē": "e", "é": "e", "ě": "e", "è": "e",
        "ī": "i", "í": "i", "ǐ": "i", "ì": "i",
        "ō": "o", "ó": "o", "ǒ": "o", "ò": "o",
        "ū": "u", "ú": "u", "ǔ": "u", "ù": "u",
        "ǖ": "ü", "ǘ": "ü", "ǚ": "ü", "ǜ": "ü",
    }
    return "".join(tone_map.get(c, c) for c in pinyin)


# --- Reading-aware homophone handling (看拼音选字 / 听音选字) ---
# An option is a homophone of the asked pinyin when ANY of its readings
# (curriculum entries, 多音字 data, pypinyin heteronyms) equals it. Two such
# options would both be correct, so they must never be offered together.
_HAN_ONLY_RE = re.compile(r"^[\u3400-\u9fff\uf900-\ufaff]+$")


def _norm_reading(pinyin) -> str:
    return unicodedata.normalize("NFC", _string_value(pinyin)).strip().lower()


@lru_cache(maxsize=1)
def _curriculum_readings_index() -> dict:
    idx: dict = {}

    def add(text, py):
        text, py = _string_value(text), _norm_reading(py)
        if text and py:
            idx.setdefault(text, set()).add(py)

    for chars in CHARACTERS.values():
        for c in chars:
            add(c.get("char"), c.get("pinyin"))
    for ws in WORDS.values():
        for w in ws:
            word, py = _string_value(w.get("word")), _string_value(w.get("pinyin"))
            add(word, py)
            syllables = py.split()
            if len(word) == len(syllables) and len(word) > 1:
                for ch, s in zip(word, syllables):
                    add(ch, s)
    for ch, pys in MULTI_PINYIN.items():
        for py in pys:
            add(ch, py)
    for ch, readings in MULTI_PINYIN_EXAMPLES.items():
        for py in readings:
            add(ch, py)
    return idx


@lru_cache(maxsize=8192)
def _text_readings(text: str) -> frozenset:
    """Every known toned reading of a character (or word)."""
    readings = set(_curriculum_readings_index().get(text, set()))
    if len(text) == 1:
        try:
            import pypinyin
            for py in pypinyin.pinyin(text, style=pypinyin.Style.TONE, heteronym=True)[0]:
                readings.add(_norm_reading(py))
        except Exception:
            pass
    return frozenset(readings)


def _is_homophone_option(candidate: dict, target_pinyin: str) -> bool:
    target = _norm_reading(target_pinyin)
    if not target:
        return False
    if _norm_reading(candidate.get("pinyin")) == target:
        return True
    return target in _text_readings(_string_value(candidate.get("char")))


def _pypinyin_reading_at(text: str, index: int) -> str:
    """pypinyin's phrase-aware reading of text[index] ('' if unknown)."""
    try:
        import pypinyin
        readings = pypinyin.pinyin(text, style=pypinyin.Style.TONE)
    except Exception:
        return ""
    if len(readings) != len(text) or not readings[index]:
        return ""
    return _norm_reading(readings[index][0])


def _listen_tts_text(char: str, pinyin: str, grade: str, lesson_num: int = 0) -> str:
    """Text to speak for a 听音选字 question so the TTS says the asked reading.

    Unambiguous characters are spoken alone. A 多音字 (or a character whose
    default reading is not the asked one) is spoken inside a context word whose
    phrase reading of that character is the asked one, e.g. 角 jué -> 角色.
    Returns '' when no safe text exists; the caller then picks another item.
    """
    char = _string_value(char)
    target = _norm_reading(pinyin)
    if len(char) != 1:
        return char  # 词语: TTS reads words with their phrase readings
    if char not in MULTI_PINYIN and _pypinyin_reading_at(char, 0) == target:
        return char
    candidates = []
    curated = MULTI_PINYIN_EXAMPLES.get(char, {}).get(pinyin, "")
    if curated:
        leading = re.split(r"[，,；;。！？!?（(]", curated, maxsplit=1)[0]
        candidates.extend(p.strip() for p in re.split(r"[、/／]", leading))
    candidates.append(_find_context_word(char, pinyin, grade, lesson_num))
    candidates.extend(_char_word_examples(char, pinyin, grade))
    for word in candidates:
        if not word or len(word) < 2 or len(word) > 6 or char not in word:
            continue
        if not _HAN_ONLY_RE.match(word):
            continue
        if word.count(char) != 1:
            continue
        if _pypinyin_reading_at(word, word.index(char)) == target:
            return word
    return ""


def _pick_listen_item(char_list: list, grade: str, lesson_num: int = 0):
    """Pick (entry, tts_text) for 听音选字, skipping items the TTS could misread."""
    pool = list(char_list)
    random.shuffle(pool)
    for entry in pool:
        tts_text = _listen_tts_text(entry["char"], entry["pinyin"], grade, lesson_num)
        if tts_text:
            return entry, tts_text
    return None, ""


def _listen_question_payload(correct: dict, others: list, grade: str, tts_text: str) -> dict:
    """Options for 听音选字: no option may share the spoken reading, and no
    option may be another character of the spoken context word."""
    pool = [c for c in others if not (tts_text != correct["char"] and c.get("char", "") in tts_text)]
    distractors = _pick_distractors(correct, pool, key="char", exclude_homophones=True)
    options = [correct["char"]] + [d["char"] for d in distractors]
    random.shuffle(options)
    q = {
        "mode": "listen_to_char",
        "question": correct["char"],
        "question_pinyin": correct["pinyin"],
        "options": options,
        "correct_index": options.index(correct["char"]),
        "answer": correct["char"],
        "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct.get("words") or [])),
    }
    if tts_text and tts_text != correct["char"]:
        q["tts_text"] = tts_text
    return q


def _generate_question(grade: str, mode: str) -> dict:
    """Generate a quiz question for the given grade and mode."""
    char_list = CHARACTERS.get(grade, [])
    if len(char_list) < 4:
        return {"error": "Not enough characters for this grade"}

    correct = random.choice(char_list)
    others = [c for c in char_list if c["char"] != correct["char"]]

    if mode == "char_to_pinyin":
        # Show character, pick correct pinyin from options
        distractors = _pick_distractors(correct, others, key="pinyin")
        options = [correct["pinyin"]] + [d["pinyin"] for d in distractors]
        random.shuffle(options)
        q = {
            "mode": mode,
            "question": correct["char"],
            "options": options,
            "correct_index": options.index(correct["pinyin"]),
            "answer": correct["pinyin"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }
        # For 多音字, show a context word so the reader knows which reading is asked
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, 0)
            if cw:
                q["context_word"] = cw
        return q

    if mode == "pinyin_to_char":
        # Show pinyin, pick correct character from options
        distractors = _pick_distractors(correct, others, key="char")
        options = [correct["char"]] + [d["char"] for d in distractors]
        random.shuffle(options)
        return {
            "mode": mode,
            "question": correct["pinyin"],
            "options": options,
            "correct_index": options.index(correct["char"]),
            "answer": correct["char"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }

    if mode == "listen_to_char":
        # TTS reads the character (or, for a 多音字, a context word with the
        # asked reading); options never include a homophone of that reading.
        picked, tts_text = _pick_listen_item(char_list, grade)
        if not picked:
            return {"error": "该年级暂无适合听音的字"}
        others = [c for c in char_list if c["char"] != picked["char"]]
        return _listen_question_payload(picked, others, grade, tts_text)

    if mode == "read_aloud":
        # Show character, user reads aloud — answer is pinyin (with tone marks)
        q = {
            "mode": mode,
            "question": correct["char"],
            "answer": correct["pinyin"],
            "answer_char": correct["char"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, 0)
            if cw:
                q["context_word"] = cw
        # What the "listen and read again" audio may say: the character, a
        # word that makes TTS use the asked reading, or "" (no safe audio).
        q["tts_text"] = _listen_tts_text(correct["char"], correct["pinyin"], grade, 0)
        return q

    if mode == "pinyin_typing":
        # Show character, handwrite pinyin
        q = {
            "mode": mode,
            "question": correct["char"],
            "answer": correct["pinyin"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
            "display_char": correct["char"],
            "display_pinyin": correct["pinyin"],
        }
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, 0)
            if cw:
                q["context_word"] = cw
        return q

    if mode == "dictation_handwrite":
        word_list = WORDS.get(grade, [])
        # Only pick multi-character words (词语), exclude single characters (识字表).
        # Also drop homophone words lacking a curated disambiguation hint — otherwise
        # the same pinyin can map to multiple valid answers with no way for the
        # student to tell which one to write.
        ciyu_list = [
            w for w in word_list
            if len(w["word"]) >= 2
            and (w["word"] in HOMOPHONE_HINTS
                 or not _pinyin_has_other_word(w["pinyin"], w["word"]))
        ]
        if not ciyu_list:
            return {"error": "该年级暂无词语数据"}
        word_entry = random.choice(ciyu_list)
        q = {
            "mode": mode,
            "question": word_entry["pinyin"],
            "answer": word_entry["word"],
        }
        if _pinyin_has_other_word(word_entry["pinyin"], word_entry["word"]):
            hint = HOMOPHONE_HINTS.get(word_entry["word"])
            if hint:
                q["homophone_hint"] = hint
        return q

    return {"error": f"Unknown mode: {mode}"}


def _pick_distractors(correct: dict, others: list, key: str, count: int = 3,
                      exclude_homophones: bool = False) -> list:
    """Pick distractor options that differ from the correct answer.

    Applies 字数 matching (single-char questions only yield single-char
    distractors; 2-char words only yield 2-char distractors; etc.) and
    prefers harder distractors — 形近字, 近音字 — before falling back to
    random same-length picks.

    Character options (看拼音选字 / 听音选字) never include a homophone of the
    asked pinyin: any option with that reading would also be a correct
    answer. exclude_homophones is kept for callers; for key="char" the
    reading-aware exclusion always applies.
    """
    correct_val = correct[key]
    correct_pinyin = correct.get("pinyin", "")
    correct_char = correct.get("char", "")

    # --- Length / syllable-count matching ---
    # For key="char": distractor chars must have the same number of hanzi.
    # For key="pinyin": distractor pinyins must have the same syllable count
    # (syllables are whitespace-separated in our data).
    if key == "char":
        target_len = len(correct_val)
        def _same_len(c):
            return len(c.get("char", "")) == target_len
    elif key == "pinyin":
        target_sylls = len(correct_val.split())
        def _same_len(c):
            return len(c.get("pinyin", "").split()) == target_sylls
    else:
        def _same_len(c):
            return True

    candidates = [c for c in others if c[key] != correct_val and _same_len(c)]

    if exclude_homophones or key == "char":
        candidates = [c for c in candidates if not _is_homophone_option(c, correct_pinyin)]

    # --- Priority pools: harder distractors first ---
    priority: list = []
    seen_vals = {correct_val}

    def _add(pool):
        for c in pool:
            v = c[key]
            if v in seen_vals:
                continue
            priority.append(c)
            seen_vals.add(v)

    if key == "char":
        # 1) 形近字 — shape-similar characters (only meaningful for single chars)
        if len(correct_char) == 1:
            shape_sim = SIMILAR_SHAPE.get(correct_char, set())
            if shape_sim:
                _add([c for c in candidates if c.get("char") in shape_sim])
        # 2) 近音字 — same base syllable, different tone
        if correct_pinyin:
            base = _strip_tone(correct_pinyin)
            _add([c for c in candidates if _strip_tone(c.get("pinyin", "")) == base])
        # 3) 同声母 / 同韵母 — further phonetic confusables
        if correct_pinyin:
            initial = _pinyin_initial(correct_pinyin)
            final = _pinyin_final(correct_pinyin)
            if initial:
                _add([c for c in candidates if _pinyin_initial(c.get("pinyin", "")) == initial])
            if final:
                _add([c for c in candidates if _pinyin_final(c.get("pinyin", "")) == final])
    elif key == "pinyin":
        # 1) Tone-variant pinyins (same base syllable)
        base = _strip_tone(correct_val)
        _add([c for c in candidates if _strip_tone(c.get("pinyin", "")) == base])
        # 2) Same initial / same final
        initial = _pinyin_initial(correct_val)
        final = _pinyin_final(correct_val)
        if initial:
            _add([c for c in candidates if _pinyin_initial(c.get("pinyin", "")) == initial])
        if final:
            _add([c for c in candidates if _pinyin_final(c.get("pinyin", "")) == final])

    random.shuffle(priority)
    result = priority[:count]

    # Fill from remaining same-length candidates if priority pools are short
    if len(result) < count:
        used = {c[key] for c in result} | {correct_val}
        remaining = [c for c in candidates if c[key] not in used]
        random.shuffle(remaining)
        result += remaining[:count - len(result)]

    # For multi-char word pinyin questions the same-length 词语 pool is
    # often too small (there are only ~40 3-char and ~60 4-char 词语 in
    # the entire corpus). If we still don't have enough distractors, build
    # synthetic ones by perturbing a single syllable of the correct pinyin
    # — using another reading of a polyphonic char, or a different-tone
    # variant of the same base syllable. These are also the exact
    # misreadings students make, so they're pedagogically better than
    # random same-length noise.
    if key == "pinyin" and len(result) < count and len(correct_char) >= 2:
        existing_vals = {correct_val} | {r[key] for r in result}
        for syn in _synthesize_word_pinyin_distractors(
                correct_char, correct_val, count - len(result)):
            if syn in existing_vals:
                continue
            result.append({"char": correct_char, "pinyin": syn, "words": []})
            existing_vals.add(syn)
            if len(result) >= count:
                break

    return result[:count]


def _synthesize_word_pinyin_distractors(word: str, correct_pinyin: str,
                                        count: int = 3) -> list[str]:
    """Build multi-char distractor pinyins by swapping one syllable.

    Sources of swap candidates, in order:
      1) Other readings of the character when it's polyphonic — these are
         the exact misreadings a student is prone to make.
      2) Other toned variants of the same base syllable seen anywhere in
         our corpus (e.g. huā/huá/huà for 花's syllable).

    Positions are tried in random order so we don't always perturb the
    first character. Returns up to `count` distinct pinyin strings, each
    different from `correct_pinyin`.
    """
    syls = correct_pinyin.split()
    if len(word) != len(syls):
        return []
    out: list[str] = []
    seen = {correct_pinyin}
    positions = list(range(len(word)))
    random.shuffle(positions)
    for pos in positions:
        ch = word[pos]
        cur = syls[pos]
        swaps: list[str] = []
        for alt in MULTI_PINYIN.get(ch, set()):
            if alt != cur and alt not in swaps:
                swaps.append(alt)
        base = _strip_tone(cur)
        for alt in PINYIN_VARIANTS_BY_BASE.get(base, set()):
            if alt != cur and alt not in swaps:
                swaps.append(alt)
        random.shuffle(swaps)
        for alt in swaps:
            new_syls = syls[:pos] + [alt] + syls[pos+1:]
            cand = " ".join(new_syls)
            if cand in seen:
                continue
            out.append(cand)
            seen.add(cand)
            if len(out) >= count:
                return out
    return out


def _generate_lesson_question(grade: str, mode: str, lessons: list) -> dict:
    """Generate a question from specific lessons only."""
    grade_lessons = LESSON_DATA.get(grade, {})
    if not grade_lessons:
        return {"error": "该年级暂无按课数据"}

    # Collect entries from the requested lessons
    shizi_entries = []  # 识字表 single chars
    ciyu_entries = []   # 词语表 compound words
    for ln in lessons:
        ld = grade_lessons.get(ln, {})
        shizi_entries.extend(ld.get("识字", []))
        ciyu_entries.extend(ld.get("词语", []))

    if mode == "dictation_handwrite":
        if not ciyu_entries:
            return {"error": "该课/单元暂无词语数据"}
        eligible = [
            w for w in ciyu_entries
            if len(w["word"]) >= 2
            and (w["word"] in HOMOPHONE_HINTS
                 or not _pinyin_has_other_word(w["pinyin"], w["word"]))
        ]
        if not eligible:
            eligible = ciyu_entries
        word_entry = random.choice(eligible)
        q = {
            "mode": mode,
            "question": word_entry["pinyin"],
            "answer": word_entry["word"],
        }
        if _pinyin_has_other_word(word_entry["pinyin"], word_entry["word"]):
            hint = HOMOPHONE_HINTS.get(word_entry["word"])
            if hint:
                q["homophone_hint"] = hint
        return q

    # For char modes, convert 识字 entries to CHARACTERS-compatible format
    if not shizi_entries:
        return {"error": "该课/单元暂无识字数据"}

    # Build char_list with {char, pinyin, words} format
    char_list = []
    for e in shizi_entries:
        char_list.append({
            "char": e["word"], "pinyin": e["pinyin"],
            "words": _char_word_examples(e["word"], e["pinyin"], grade),
        })

    if len(char_list) < 2:
        return {"error": "该课字数太少，无法出题"}

    correct = random.choice(char_list)
    # Use full grade characters for distractors so there are enough options
    all_chars = CHARACTERS.get(grade, [])
    # Also include other lesson chars as distractor pool
    distractor_pool = [c for c in char_list if c["char"] != correct["char"]]
    distractor_pool += [c for c in all_chars if c["char"] != correct["char"]]

    if mode == "char_to_pinyin":
        distractors = _pick_distractors(correct, distractor_pool, key="pinyin")
        options = [correct["pinyin"]] + [d["pinyin"] for d in distractors]
        random.shuffle(options)
        q = {
            "mode": mode, "question": correct["char"], "options": options,
            "correct_index": options.index(correct["pinyin"]),
            "answer": correct["pinyin"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            ln0 = lessons[0] if lessons else 0
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, ln0)
            if cw:
                q["context_word"] = cw
        return q

    if mode == "pinyin_to_char":
        distractors = _pick_distractors(correct, distractor_pool, key="char")
        options = [correct["char"]] + [d["char"] for d in distractors]
        random.shuffle(options)
        return {
            "mode": mode, "question": correct["pinyin"], "options": options,
            "correct_index": options.index(correct["char"]),
            "answer": correct["char"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }

    if mode == "listen_to_char":
        ln0 = lessons[0] if lessons else 0
        picked, tts_text = _pick_listen_item(char_list, grade, ln0)
        if not picked:
            return {"error": "该课暂无适合听音的字"}
        pool = [c for c in char_list if c["char"] != picked["char"]]
        pool += [c for c in all_chars if c["char"] != picked["char"]]
        return _listen_question_payload(picked, pool, grade, tts_text)

    if mode == "pinyin_typing":
        q = {
            "mode": mode,
            "question": correct["char"],
            "answer": correct["pinyin"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
            "display_char": correct["char"],
            "display_pinyin": correct["pinyin"],
        }
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            ln0 = lessons[0] if lessons else 0
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, ln0)
            if cw:
                q["context_word"] = cw
        return q

    if mode == "read_aloud":
        q = {
            "mode": mode,
            "question": correct["char"],
            "answer": correct["pinyin"],
            "answer_char": correct["char"],
            "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
        }
        if correct["char"] in MULTI_PINYIN:
            q["is_polyphonic"] = True
            ln0 = lessons[0] if lessons else 0
            cw = _find_context_word(correct["char"], correct["pinyin"], grade, ln0)
            if cw:
                q["context_word"] = cw
        q["tts_text"] = _listen_tts_text(correct["char"], correct["pinyin"], grade, lessons[0] if lessons else 0)
        return q

    return {"error": f"Unknown mode: {mode}"}


@app.route("/")
def index():
    resp = make_response(render_template("index.html"))
    # Always load the current page JS: old cached copies cannot report attempts.
    resp.headers["Cache-Control"] = "no-store"
    return resp


# The main page sends this header on every request. A tab still running the
# pre-attempts JS does not, and must reload before starting counted work.
CLIENT_VERSION_HEADER = "X-Client-Version"
CLIENT_VERSION = "attempts-1"


def _stale_client_response():
    if request.headers.get(CLIENT_VERSION_HEADER, "") == CLIENT_VERSION:
        return None
    return jsonify({"error": STALE_CLIENT_MESSAGE, "stale": True}), 409


_USERNAME_RE = re.compile(r"^[A-Za-z0-9_\-\u3400-\u9fff\uf900-\ufaff]+$")


@app.route("/api/register", methods=["POST"])
def register():
    if _rate_limited(f"register:{_client_ip()}", 5, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = _json_body()
    username = _string_value(data.get("username")).strip()
    password = _string_value(data.get("password"))

    if not username or not password:
        return jsonify({"error": "用户名和密码不能为空"}), 400
    if len(username) > 20:
        return jsonify({"error": "用户名不能超过20个字符"}), 400
    # New names only (existing accounts keep logging in with any name).
    if not _USERNAME_RE.match(username):
        return jsonify({"error": "用户名只能包含汉字、字母、数字、下划线和短横线"}), 400
    if len(password) < 4:
        return jsonify({"error": "密码至少需要4个字符"}), 400

    db = get_db()
    existing = db.execute("SELECT id FROM users WHERE username = %s", (username,)).fetchone()
    if existing:
        return jsonify({"error": "用户名已存在"}), 409

    pw_hash = hash_password(password)
    cursor = db.execute("INSERT INTO users (username, password_hash) VALUES (%s, %s) RETURNING id", (username, pw_hash))
    user_id = cursor.fetchone()["id"]
    db.commit()
    session.clear()
    session.permanent = True
    session["user_id"] = user_id
    session["username"] = username
    return jsonify({"username": username, "csrf_token": _generate_csrf_token()})


@app.route("/api/login", methods=["POST"])
def login():
    if _rate_limited(f"login:{_client_ip()}", 10, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = _json_body()
    username = _string_value(data.get("username")).strip()
    password = _string_value(data.get("password"))

    if not username or not password:
        return jsonify({"error": "用户名和密码不能为空"}), 400

    db = get_db()
    user = db.execute("SELECT * FROM users WHERE username = %s", (username,)).fetchone()
    if not user or not verify_password(password, user["password_hash"]):
        return jsonify({"error": "用户名或密码错误"}), 401

    _migrate_password_if_needed(db, user["id"], password, user["password_hash"])
    db.commit()

    session.clear()
    session.permanent = True
    session["user_id"] = user["id"]
    session["username"] = username
    return jsonify({"username": username, "csrf_token": _generate_csrf_token()})


@app.route("/api/logout", methods=["POST"])
def logout():
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/me")
def me():
    if "user_id" not in session:
        return jsonify({"logged_in": False})
    return jsonify({"logged_in": True, "username": session["username"]})


# ---------------------------------------------------------------------------
# Parental control
# ---------------------------------------------------------------------------

PARENT_SESSION_SECONDS = 2 * 60 * 60


def _current_parent_user_id():
    """Return the child user_id this session is acting as a parent for, or None.
    Like admin rights, a parent login expires after 2 hours so it does not
    stay usable on the child's device."""
    puid = session.get("parent_user_id")
    if not puid:
        return None
    try:
        parent_at = float(session.get("parent_at") or 0)
    except (TypeError, ValueError):
        parent_at = 0
    now = _time_mod.time()
    if not parent_at or now - parent_at > PARENT_SESSION_SECONDS or parent_at > now + 60:
        for key in ("parent_user_id", "parent_child_username", "parent_at"):
            session.pop(key, None)
        return None
    return puid


def _active_homework_plans(db, user_id):
    """Return at most one active homework plan per mode for a user."""
    rows = db.execute(
        """SELECT * FROM homework_plans
           WHERE user_id = %s AND active = 1
           ORDER BY CASE mode
                      WHEN 'by_lesson' THEN 0
                      WHEN 'book_review' THEN 1
                      ELSE 2
                    END,
                    id DESC""",
        (user_id,),
    ).fetchall()
    plans = []
    seen_modes = set()
    for row in rows:
        mode = row["mode"] if "mode" in row.keys() else "by_lesson"
        if mode in seen_modes:
            continue
        seen_modes.add(mode)
        plans.append(row)
    return plans


def _homework_plan_info(plan):
    rec_grade = plan["recognition_grade"] or plan["grade"]
    wrt_grade = plan["writing_grade"] or plan["grade"]
    p_mode = plan["mode"] if "mode" in plan.keys() else "by_lesson"
    rec_lesson = plan["recognition_lesson"]
    wrt_lesson = plan["writing_lesson"]
    book_review_completed = False
    rec_completed = False
    wrt_completed = False
    if p_mode == "book_review":
        rec_total = BOOK_REVIEW_DAYS
        wrt_total = BOOK_REVIEW_DAYS
        rec_completed = _book_review_type_completed(plan["grade"], "recognition", rec_lesson)
        wrt_completed = _book_review_type_completed(plan["grade"], "writing", wrt_lesson)
        book_review_completed = rec_completed and wrt_completed
        rec_lesson = min(rec_lesson, BOOK_REVIEW_DAYS)
        wrt_lesson = min(wrt_lesson, BOOK_REVIEW_DAYS)
    else:
        rec_total = len(HOMEWORK_LESSONS.get(rec_grade, {}))
        wrt_total = len(HOMEWORK_LESSONS.get(wrt_grade, {}))
    return {
        "id": plan["id"],
        "grade": plan["grade"],
        "grade_short": grade_short_name(plan["grade"]),
        "recognition_grade": rec_grade,
        "writing_grade": wrt_grade,
        "recognition_lesson": rec_lesson,
        "writing_lesson": wrt_lesson,
        "rec_total_lessons": rec_total,
        "wrt_total_lessons": wrt_total,
        "total_lessons": max(rec_total, wrt_total),
        "mode": p_mode,
        "active": plan["active"] if "active" in plan.keys() else 1,
        "book_review_completed": book_review_completed,
        "recognition_completed": rec_completed,
        "writing_completed": wrt_completed,
    }


@app.route("/api/user/set_parent_password", methods=["POST"])
def set_parent_password():
    """Deprecated: parent password setup now belongs on the parent page."""
    return jsonify({"error": "请在家长登录页面设置或修改家长密码"}), 400


@app.route("/api/user/parent_status")
def user_parent_status():
    """Tell the logged-in user whether a parent password is set."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    row = db.execute(
        "SELECT parent_password_hash FROM users WHERE id = %s",
        (session["user_id"],),
    ).fetchone()
    return jsonify({"has_parent_password": bool(row and row["parent_password_hash"])})


# ---------------------------------------------------------------------------
# Password change & email-based recovery
# ---------------------------------------------------------------------------

@app.route("/api/user/security_status")
def user_security_status():
    """Return the logged-in user's recovery email status + parent password flag."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    row = db.execute(
        "SELECT email, parent_password_hash FROM users WHERE id = %s",
        (session["user_id"],),
    ).fetchone()
    if not row:
        return jsonify({"error": "用户不存在"}), 404
    return jsonify({
        "email": row["email"] or "",
        "email_masked": _mask_email(row["email"] or ""),
        "has_email": bool(row["email"]),
        "has_parent_password": bool(row["parent_password_hash"]),
    })


@app.route("/api/user/set_email", methods=["POST"])
def user_set_email():
    """Set or update the logged-in user's recovery email. Requires current login password."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    if _rate_limited(_rate_key("set_email"), 10, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = _json_body()
    email = _string_value(data.get("email")).strip()
    current_pw = data.get("current_password") or ""
    if not _looks_like_email(email):
        return jsonify({"error": "请输入有效的邮箱地址"}), 400
    db = get_db()
    row = db.execute(
        "SELECT password_hash, parent_password_hash FROM users WHERE id = %s",
        (session["user_id"],),
    ).fetchone()
    if not row or not verify_password(current_pw, row["password_hash"]):
        return jsonify({"error": "当前登录密码错误"}), 403
    # Once a parent password exists, the recovery email is a parent decision.
    if row["parent_password_hash"]:
        parent_pw = data.get("parent_password") or ""
        if not parent_pw or not verify_password(parent_pw, row["parent_password_hash"]):
            return jsonify({
                "error": "已设置家长密码，修改找回邮箱需要输入家长密码",
                "needs_parent_password": True,
            }), 403
    db.execute("UPDATE users SET email = %s WHERE id = %s", (email, session["user_id"]))
    db.commit()
    return jsonify({"ok": True, "email_masked": _mask_email(email)})


@app.route("/api/user/send_reset_code", methods=["POST"])
def user_send_reset_code():
    """Send a reset code to the user's recovery email.

    For "login" target the user does NOT need to be logged in (this is the
    forgot-password flow); username + email-on-record must match.
    """
    if _rate_limited(f"send_reset_code:{_client_ip()}", 5, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = _json_body()
    target = data.get("target") or ""
    if target != "login":
        return jsonify({"error": "无效请求"}), 400

    db = get_db()
    username = _string_value(data.get("username")).strip()
    if not username:
        return jsonify({"error": "请输入用户名"}), 400
    user = db.execute(
        "SELECT id, username, email FROM users WHERE username = %s",
        (username,),
    ).fetchone()

    if not user:
        # Don't reveal whether the username exists.
        return jsonify({"ok": True, "sent": False, "message": "如果该账号存在并设置了找回邮箱，验证码已发送"})

    if not user["email"]:
        return jsonify({"error": "该账号没有设置找回邮箱，无法通过邮件重置；请联系管理员"}), 400

    user_dict = dict(user)
    ok, err = _store_and_send_reset_code(db, user_dict, target)
    if not ok:
        return jsonify({"error": err}), 500
    return jsonify({"ok": True, "sent": True, "email_masked": _mask_email(user["email"])})


@app.route("/api/user/change_password", methods=["POST"])
def user_change_password():
    """Change the user's login password.

    Body fields:
      target: 'login'
      mode:   'current' (verify with current login password) or 'code' (verify with email reset code)
      current_password / code: depending on mode
      username: required only for forgot-login (mode=code, target=login, no session)
      new_password: the new login password (4+ chars)
    """
    if _rate_limited(_rate_key("change_pw"), 10, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = _json_body()
    target = data.get("target") or ""
    mode = data.get("mode") or ""
    new_pw = data.get("new_password") or ""
    if target != "login" or mode not in ("current", "code"):
        return jsonify({"error": "无效请求"}), 400

    db = get_db()
    user = None

    if mode == "code" and target == "login" and "user_id" not in session:
        # Forgot-login flow: username + code identifies the account.
        username = _string_value(data.get("username")).strip()
        if not username:
            return jsonify({"error": "请输入用户名"}), 400
        user = db.execute("SELECT * FROM users WHERE username = %s", (username,)).fetchone()
    else:
        if "user_id" not in session:
            return jsonify({"error": "未登录"}), 401
        user = db.execute("SELECT * FROM users WHERE id = %s", (session["user_id"],)).fetchone()

    if not user:
        return jsonify({"error": "用户名或验证码错误"}), 401

    if mode == "current":
        if not verify_password(data.get("current_password") or "", user["password_hash"]):
            return jsonify({"error": "当前登录密码错误"}), 403
    else:  # mode == "code"
        if not _consume_reset_code(db, user["id"], target, data.get("code") or ""):
            return jsonify({"error": "验证码无效或已过期"}), 403

    if len(new_pw) < 4:
        return jsonify({"error": "新密码至少需要4个字符"}), 400
    db.execute("UPDATE users SET password_hash = %s WHERE id = %s", (hash_password(new_pw), user["id"]))
    db.commit()
    # If the user wasn't logged in (forgot-password flow), establish a
    # fresh session so they're signed in with the new password.
    if "user_id" not in session:
        session.clear()
        session.permanent = True
        session["user_id"] = user["id"]
        session["username"] = user["username"]
    return jsonify({"ok": True})


@app.route("/api/parent/login", methods=["POST"])
def parent_login():
    if _rate_limited(f"parent_login:{_client_ip()}", 10, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = _json_body()
    username = _string_value(data.get("username")).strip()
    password = _string_value(data.get("password"))
    if not username or not password:
        return jsonify({"error": "用户名和家长密码不能为空"}), 400
    db = get_db()
    row = db.execute(
        "SELECT id, username, parent_password_hash FROM users WHERE username = %s",
        (username,),
    ).fetchone()
    if not row or not row["parent_password_hash"]:
        return jsonify({"error": "该用户未设置家长密码"}), 401
    if not verify_password(password, row["parent_password_hash"]):
        return jsonify({"error": "家长密码错误"}), 401

    # Parent session is separate from the child's login session — clear
    # both sides to avoid any confusion between the two roles.
    session.clear()
    session.permanent = False
    session["parent_user_id"] = row["id"]
    session["parent_child_username"] = row["username"]
    session["parent_at"] = _time_mod.time()
    return jsonify({
        "ok": True,
        "child_id": row["id"],
        "child_username": row["username"],
        "csrf_token": _generate_csrf_token(),
    })


@app.route("/api/parent/set_password", methods=["POST"])
def parent_set_password():
    """Set or reset the parent password from the parent page.

    This verifies the child account's login password, so the parent password
    setup no longer depends on the child already being logged in elsewhere.
    """
    if _rate_limited(f"parent_set_password:{_client_ip()}", 10, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = _json_body()
    username = _string_value(data.get("username")).strip()
    child_password = data.get("child_password") or ""
    new_pw = data.get("new_password") or ""

    if not username or not child_password:
        return jsonify({"error": "请输入孩子用户名和孩子账号登录密码"}), 400
    if len(new_pw) < 4:
        return jsonify({"error": "家长密码至少需要4个字符"}), 400

    db = get_db()
    user = db.execute("SELECT * FROM users WHERE username = %s", (username,)).fetchone()
    if not user or not verify_password(child_password, user["password_hash"]):
        return jsonify({"error": "孩子用户名或登录密码错误"}), 401
    # The child knows his own login password, so it may only be used for the
    # first-time setup. Replacing an existing parent password needs the
    # current parent password (forgotten: the administrator resets it).
    if user["parent_password_hash"]:
        current_parent_pw = data.get("current_parent_password") or ""
        if not current_parent_pw:
            return jsonify({
                "error": "已设置家长密码。修改请先用原家长密码登录后在“修改家长密码”里修改；忘记了请联系管理员在后台重置家长密码",
                "has_parent_password": True,
                "needs_current_parent_password": True,
            }), 403
        if not verify_password(current_parent_pw, user["parent_password_hash"]):
            return jsonify({"error": "原家长密码错误", "needs_current_parent_password": True}), 403

    _migrate_password_if_needed(db, user["id"], child_password, user["password_hash"])
    db.execute(
        "UPDATE users SET parent_password_hash = %s WHERE id = %s",
        (hash_password(new_pw), user["id"]),
    )
    db.commit()
    return jsonify({"ok": True, "child_username": user["username"]})


@app.route("/api/parent/change_password", methods=["POST"])
def parent_change_password():
    """Change or clear the parent password while logged in as parent."""
    if _rate_limited(_rate_key("parent_change_password"), 10, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    uid = _current_parent_user_id()
    if not uid:
        return jsonify({"error": "需要家长登录"}), 401

    data = _json_body()
    current_pw = data.get("current_parent_password") or ""
    new_pw = data.get("new_password") or ""
    if not current_pw:
        return jsonify({"error": "请输入当前家长密码"}), 400

    db = get_db()
    user = db.execute(
        "SELECT id, parent_password_hash FROM users WHERE id = %s",
        (uid,),
    ).fetchone()
    if not user or not user["parent_password_hash"]:
        return jsonify({"error": "该用户未设置家长密码"}), 400
    if not verify_password(current_pw, user["parent_password_hash"]):
        return jsonify({"error": "当前家长密码错误"}), 403

    if new_pw == "":
        db.execute("UPDATE users SET parent_password_hash = '' WHERE id = %s", (uid,))
        db.commit()
        session.clear()
        return jsonify({"ok": True, "cleared": True})

    if len(new_pw) < 4:
        return jsonify({"error": "家长密码至少需要4个字符"}), 400

    db.execute(
        "UPDATE users SET parent_password_hash = %s WHERE id = %s",
        (hash_password(new_pw), uid),
    )
    db.commit()
    return jsonify({"ok": True})


@app.route("/api/parent/logout", methods=["POST"])
def parent_logout():
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/parent/me")
def parent_me():
    uid = _current_parent_user_id()
    if not uid:
        return jsonify({"logged_in": False})
    return jsonify({
        "logged_in": True,
        "child_id": uid,
        "child_username": session.get("parent_child_username", ""),
    })


def _game_time_records(db, user_id, limit=50):
    exchanges = db.execute(
        """SELECT exchange_date, coins, minutes
           FROM exchange_records
           WHERE user_id = %s
           ORDER BY exchange_date DESC, created_at DESC, id DESC
           LIMIT %s""",
        (user_id, limit),
    ).fetchall()
    usage = db.execute(
        """SELECT id, usage_date, minutes, purpose, source_exchange_id
           FROM game_usage_records
           WHERE user_id = %s AND voided_at IS NULL
           ORDER BY usage_date DESC, created_at DESC, id DESC
           LIMIT %s""",
        (user_id, limit),
    ).fetchall()
    return [dict(r) for r in exchanges], [dict(r) for r in usage]


@app.route("/api/parent/overview")
def parent_overview():
    uid = _current_parent_user_id()
    if not uid:
        return jsonify({"error": "需要家长登录"}), 401
    db = get_db()
    user = db.execute(
        "SELECT id, username, coins, game_minutes, created_at FROM users WHERE id = %s",
        (uid,),
    ).fetchone()
    if not user:
        return jsonify({"error": "用户不存在"}), 404

    plan_infos = [_homework_plan_info(p) for p in _active_homework_plans(db, uid)]
    plan_dict = plan_infos[0] if plan_infos else None

    today = _today_str()
    today_assignments = db.execute(
        """SELECT id, type, grade, lesson_num, mode, status,
                  total_questions, correct_answers, time_spent
           FROM daily_assignments
           WHERE user_id = %s AND date = %s
           ORDER BY CASE mode
                      WHEN 'by_lesson' THEN 0
                      WHEN 'book_review' THEN 1
                      ELSE 2
                    END,
                    type, id""",
        (uid, today),
    ).fetchall()

    recent_assignments = db.execute(
        """SELECT date, type, grade, lesson_num, mode, status,
                  total_questions, correct_answers, time_spent
           FROM daily_assignments
           WHERE user_id = %s AND date >= %s
           ORDER BY date DESC,
                    CASE mode
                      WHEN 'by_lesson' THEN 0
                      WHEN 'book_review' THEN 1
                      ELSE 2
                    END,
                    type, id""",
        (uid, (_today() - timedelta(days=14)).isoformat()),
    ).fetchall()

    wrong_count_row = db.execute(
        "SELECT COUNT(*) as cnt FROM wrong_answers WHERE user_id = %s",
        (uid,),
    ).fetchone()
    mastered_count_row = db.execute(
        "SELECT COUNT(*) as cnt FROM wrong_answer_events WHERE user_id = %s AND mastered = 1",
        (uid,),
    ).fetchone()

    coin_totals = db.execute(
        """SELECT source,
                  COALESCE(SUM(CASE WHEN amount > 0 THEN amount ELSE 0 END), 0) as earned,
                  COALESCE(SUM(CASE WHEN amount < 0 THEN -amount ELSE 0 END), 0) as spent
           FROM coin_transactions WHERE user_id = %s GROUP BY source""",
        (uid,),
    ).fetchall()
    exchange_recent, game_usage_recent = _game_time_records(db, uid, limit=50)

    return jsonify({
        "user": dict(user),
        "plan": plan_dict,
        "plans": plan_infos,
        "today_assignments": [dict(r) for r in today_assignments],
        "recent_assignments": [dict(r) for r in recent_assignments],
        "wrong_count": wrong_count_row["cnt"] if wrong_count_row else 0,
        "mastered_count": mastered_count_row["cnt"] if mastered_count_row else 0,
        "coin_totals": [dict(r) for r in coin_totals],
        "exchange_recent": exchange_recent,
        "game_usage_recent": game_usage_recent,
        "grades": list(CHARACTERS.keys()),
        "lesson_counts": lesson_counts_by_grade(),
        "book_review_days": BOOK_REVIEW_DAYS,
    })


@app.route("/api/parent/homework/plan", methods=["POST"])
def parent_set_plan():
    """Set/update the child's homework plan. Mirrors the admin endpoint but
    scoped to the parent's own child."""
    uid = _current_parent_user_id()
    if not uid:
        return jsonify({"error": "需要家长登录"}), 401

    data = _json_body()
    grade = data.get("grade", "")
    rec_grade = data.get("recognition_grade") or grade
    wrt_grade = data.get("writing_grade") or grade
    try:
        rec_lesson = int(data.get("recognition_lesson", 1) or 1)
        wrt_lesson = int(data.get("writing_lesson", 1) or 1)
    except (TypeError, ValueError):
        return jsonify({"error": "课号无效"}), 400
    mode = data.get("mode", "by_lesson")
    if mode not in ("by_lesson", "book_review"):
        mode = "by_lesson"
    if grade not in CHARACTERS:
        return jsonify({"error": "年级无效"}), 400
    if mode == "book_review":
        if not (1 <= rec_lesson <= BOOK_REVIEW_DAYS and 1 <= wrt_lesson <= BOOK_REVIEW_DAYS):
            return jsonify({"error": f"分册复习天数需在 1-{BOOK_REVIEW_DAYS} 之间"}), 400
    else:
        # Each homework type is validated against its own book.
        for type_grade, type_lesson in ((rec_grade, rec_lesson), (wrt_grade, wrt_lesson)):
            if type_grade not in HOMEWORK_LESSONS:
                return jsonify({"error": "年级无效"}), 400
            total_lessons = len(HOMEWORK_LESSONS.get(type_grade, {}))
            if not (1 <= type_lesson <= total_lessons):
                return jsonify({"error": f"{type_grade} 共 {total_lessons} 课，课号需在 1-{total_lessons} 之间"}), 400

    db = get_db()
    with _user_homework_lock(db, uid):
        # Keep one active plan per mode, so by-lesson homework and book review
        # can coexist without overwriting each other.
        db.execute("UPDATE homework_plans SET active = 0 WHERE user_id = %s AND mode = %s", (uid, mode))
        # Insert new plan
        db.execute(
            """INSERT INTO homework_plans
                    (user_id, grade, recognition_grade, writing_grade,
                     recognition_lesson, writing_lesson, mode, active)
               VALUES (%s, %s, %s, %s, %s, %s, %s, 1)""",
            (uid, grade, rec_grade, wrt_grade, rec_lesson, wrt_lesson, mode),
        )
        # Clear pending assignments of this mode (today's and carried-over
        # ones) so the new plan takes effect immediately.
        today = _today_str()
        db.execute(
            "DELETE FROM daily_assignments WHERE user_id = %s AND date <= %s AND status = 'pending' AND mode = %s",
            (uid, today, mode),
        )
        db.commit()
    return jsonify({"ok": True})


@app.route("/parent")
def parent_page():
    return render_template(
        "parent.html",
        grades=list(CHARACTERS.keys()),
        lesson_counts=lesson_counts_by_grade(),
        book_review_days=BOOK_REVIEW_DAYS,
    )


def _smtp_config():
    """Return (host, port, user, pwd, sender, use_ssl) or None if SMTP isn't configured."""
    host = os.environ.get("SMTP_HOST", "").strip()
    user = os.environ.get("SMTP_USER", "").strip()
    pwd = os.environ.get("SMTP_PASSWORD", "").strip()
    if not (host and user and pwd):
        return None
    port = int(os.environ.get("SMTP_PORT", "587"))
    sender = os.environ.get("SMTP_FROM", user).strip() or user
    use_ssl = os.environ.get("SMTP_USE_SSL", "").strip() in ("1", "true", "True")
    return (host, port, user, pwd, sender, use_ssl)


def _send_email(to_email: str, subject: str, body: str, reply_to: str = "", attachments=None) -> tuple[bool, str]:
    """Send a plain-text email. Returns (ok, error)."""
    cfg = _smtp_config()
    if cfg is None:
        return False, "smtp_not_configured"
    host, port, user, pwd, sender, use_ssl = cfg
    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"] = sender
    msg["To"] = to_email
    if reply_to:
        msg["Reply-To"] = reply_to
    msg.set_content(body)
    for att in attachments or []:
        content = att.get("content") or b""
        mime = att.get("mime") or "application/octet-stream"
        filename = att.get("filename") or "attachment"
        maintype, _, subtype = mime.partition("/")
        msg.add_attachment(content, maintype=maintype or "application", subtype=subtype or "octet-stream", filename=filename)
    try:
        if use_ssl:
            with smtplib.SMTP_SSL(host, port, timeout=10) as s:
                s.login(user, pwd)
                s.send_message(msg)
        else:
            with smtplib.SMTP(host, port, timeout=10) as s:
                s.ehlo()
                s.starttls()
                s.login(user, pwd)
                s.send_message(msg)
        return True, ""
    except Exception as e:
        return False, str(e)[:500]


def _send_contact_email(from_name: str, reply_email: str, subject: str, message: str, image_attachment=None) -> tuple[bool, str]:
    """Send a contact-us message to ADMIN_CONTACT_EMAIL via SMTP."""
    attachments = [image_attachment] if image_attachment else None
    body = "\n".join([
        f"来自用户: {from_name or '(匿名)'}",
        f"回复邮箱: {reply_email or '(未填写)'}",
        f"图片附件: {image_attachment['filename']}" if image_attachment else "图片附件: 无",
        "",
        message or "",
    ])
    return _send_email(
        ADMIN_CONTACT_EMAIL,
        f"[汉字游戏 留言] {subject or '(无主题)'}",
        body,
        reply_to=reply_email,
        attachments=attachments,
    )


def _verify_admin_password(password: str) -> bool:
    """Check an admin password without mutating session state."""
    password = password or ""
    if ADMIN_PASSWORD_HASH:
        return bcrypt.checkpw(password.encode(), ADMIN_PASSWORD_HASH.encode())
    if _legacy_admin_pw:
        return _hmac.compare_digest(password, _legacy_admin_pw)
    return False


def _parse_contact_image(image_data):
    """Validate and decode one contact-us image attachment."""
    if not image_data:
        return None, ""
    if not isinstance(image_data, dict):
        return None, "图片数据格式不正确"

    name = os.path.basename((image_data.get("name") or "bug-report-image").strip())[:120]
    mime = (image_data.get("mime") or "").strip().lower()
    raw_data = (image_data.get("data") or "").strip()
    if not raw_data:
        return None, ""

    if raw_data.startswith("data:"):
        header, _, raw_data = raw_data.partition(",")
        if ";base64" not in header:
            return None, "图片格式不正确"
        if not mime:
            mime = header[5:].split(";", 1)[0].lower()

    allowed = {"image/png", "image/jpeg", "image/gif", "image/webp"}
    if mime not in allowed:
        return None, "图片只能是 PNG、JPG、GIF 或 WebP 格式"

    try:
        content = base64.b64decode(raw_data, validate=True)
    except Exception:
        return None, "图片读取失败，请重新选择"
    if len(content) > 5 * 1024 * 1024:
        return None, "图片不能超过 5MB"
    if not name:
        ext = {"image/png": "png", "image/jpeg": "jpg", "image/gif": "gif", "image/webp": "webp"}[mime]
        name = f"bug-report.{ext}"

    return {
        "filename": name,
        "mime": mime,
        "data": base64.b64encode(content).decode("ascii"),
        "content": content,
    }, ""


def _mask_email(email: str) -> str:
    """Mask an email for display: 'fcyucn@gmail.com' -> 'f***n@gmail.com'."""
    if not email or "@" not in email:
        return ""
    local, _, domain = email.partition("@")
    if len(local) <= 2:
        masked_local = local[0] + "*"
    else:
        masked_local = local[0] + "*" * (len(local) - 2) + local[-1]
    return f"{masked_local}@{domain}"


def _looks_like_email(s: str) -> bool:
    s = (s or "").strip()
    if not s or "@" not in s or len(s) > 200:
        return False
    local, _, domain = s.partition("@")
    if not local or not domain or "." not in domain:
        return False
    return True


def _generate_reset_code() -> str:
    """Generate a 6-digit numeric code."""
    return f"{secrets.randbelow(1000000):06d}"


def _hash_reset_code(code: str) -> str:
    return hashlib.sha256(code.encode()).hexdigest()


def _store_and_send_reset_code(db, user_row, target: str) -> tuple[bool, str]:
    """Generate a reset code, store its hash, email it to the user. Returns (ok, error_msg).

    On smtp_not_configured we still rotate the code so old ones don't outlive
    the request, but the caller should surface a friendly error.
    """
    if not user_row.get("email"):
        return False, "用户没有设置找回邮箱"
    code = _generate_reset_code()
    expires_at = datetime.utcnow() + timedelta(minutes=15)
    # Invalidate any prior unused codes for this target.
    db.execute(
        "UPDATE password_reset_codes SET used = 1 WHERE user_id = %s AND target = %s AND used = 0",
        (user_row["id"], target),
    )
    db.execute(
        "INSERT INTO password_reset_codes (user_id, target, code_hash, expires_at) VALUES (%s, %s, %s, %s)",
        (user_row["id"], target, _hash_reset_code(code), expires_at),
    )
    db.commit()
    label = "登录密码" if target == "login" else "家长密码"
    body = (
        f"你正在为 {user_row['username']} 重置「{label}」。\n\n"
        f"验证码: {code}\n"
        f"有效期: 15 分钟\n\n"
        f"如果不是你本人操作，请忽略此邮件。"
    )
    ok, err = _send_email(user_row["email"], f"[汉字小达人] {label}重置验证码", body)
    if not ok:
        return False, "邮件发送失败，请稍后再试" if err == "smtp_not_configured" else f"邮件发送失败: {err}"
    return True, ""


def _consume_reset_code(db, user_id: int, target: str, code: str) -> bool:
    """Verify a reset code; mark used on success. Returns True if valid."""
    if not code or len(code) != 6 or not code.isdigit():
        return False
    row = db.execute(
        """SELECT id FROM password_reset_codes
           WHERE user_id = %s AND target = %s AND used = 0
                 AND code_hash = %s AND expires_at > %s
           ORDER BY id DESC LIMIT 1""",
        (user_id, target, _hash_reset_code(code), datetime.utcnow()),
    ).fetchone()
    if not row:
        return False
    db.execute("UPDATE password_reset_codes SET used = 1 WHERE id = %s", (row["id"],))
    return True


@app.route("/contact")
def contact_page():
    return render_template(
        "contact.html",
        admin_email=ADMIN_CONTACT_EMAIL,
        username=session.get("username", ""),
    )


@app.route("/api/contact", methods=["POST"])
def contact_api():
    """Accept a contact-us message. Non-logged-in users can submit too."""
    if _rate_limited(_rate_key("contact"), 5, 300):
        return jsonify({"error": "提交过于频繁，请稍后再试"}), 429

    data = _json_body()
    subject = _string_value(data.get("subject")).strip()[:200]
    message = _string_value(data.get("message")).strip()
    reply_email = _string_value(data.get("reply_email")).strip()[:200]
    if not message:
        return jsonify({"error": "请填写留言内容"}), 400
    if len(message) > 4000:
        return jsonify({"error": "留言过长（4000字以内）"}), 400

    user_id = session.get("user_id")
    username = session.get("username", "") or _string_value(data.get("username")).strip()[:50]
    image_attachment, image_error = _parse_contact_image(data.get("image"))
    if image_error:
        return jsonify({"error": image_error}), 400

    # Send email first — capture result so we can store alongside the message.
    ok, err = _send_contact_email(username, reply_email, subject, message, image_attachment=image_attachment)

    db = get_db()
    db.execute(
        """INSERT INTO contact_messages
                (user_id, username, reply_email, subject, message,
                 image_name, image_mime, image_data, email_sent, email_error)
           VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)""",
        (
            user_id, username, reply_email, subject, message,
            image_attachment["filename"] if image_attachment else "",
            image_attachment["mime"] if image_attachment else "",
            image_attachment["data"] if image_attachment else "",
            1 if ok else 0, "" if ok else err,
        ),
    )
    db.commit()

    return jsonify({
        "ok": True,
        "email_sent": ok,
        "admin_email": ADMIN_CONTACT_EMAIL,
    })


@app.route("/api/admin/messages")
def admin_messages():
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    db = get_db()
    rows = db.execute(
        """SELECT id, user_id, username, reply_email, subject, message,
                  image_name, image_mime, image_data,
                  email_sent, email_error, created_at
           FROM contact_messages ORDER BY created_at DESC LIMIT 100"""
    ).fetchall()
    messages = []
    for row in rows:
        msg = dict(row)
        msg["has_image"] = bool(msg.get("image_data"))
        msg.pop("image_data", None)
        messages.append(msg)
    return jsonify({"messages": messages})


@app.route("/api/admin/messages/<int:message_id>/image")
def admin_message_image(message_id):
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    db = get_db()
    row = db.execute(
        "SELECT image_name, image_mime, image_data FROM contact_messages WHERE id = %s",
        (message_id,),
    ).fetchone()
    if not row or not row["image_data"]:
        return jsonify({"error": "图片不存在或已损坏"}), 404
    try:
        content = base64.b64decode(row["image_data"], validate=True)
    except Exception:
        return jsonify({"error": "图片不存在或已损坏"}), 404
    mime = row["image_mime"] or "application/octet-stream"
    filename = (row["image_name"] or "message-image.png").replace('"', "")
    disposition = "attachment" if request.args.get("download") else "inline"
    return Response(
        content,
        mimetype=mime,
        headers={"Content-Disposition": f'{disposition}; filename="{filename}"'},
    )


@app.route("/api/scores", methods=["GET", "POST"])
def scores_api():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401

    if request.method == "POST":
        data = request.get_json(force=True, silent=True)
        if not data:
            return jsonify({"error": "无效的请求数据"}), 400
        if not isinstance(data, dict):
            return jsonify({"error": "无效的请求数据"}), 400
        if _rate_limited(f"scores:{session['user_id']}", 60, 600):
            return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
        grade = _string_value(data.get("grade", ""))[:20]
        mode = _string_value(data.get("mode", ""))[:40]
        try:
            score = int(data.get("score", 0) or 0)
            combo_max = int(data.get("combo_max", 0) or 0)
            total_questions = int(data.get("total_questions", 0) or 0)
            correct_answers = int(data.get("correct_answers", 0) or 0)
        except (TypeError, ValueError):
            return jsonify({"error": "无效分数"}), 400

        if score < 0:
            return jsonify({"error": "无效分数"}), 400
        if total_questions <= 0:
            return jsonify({"ok": True})

        db = get_db()
        # The leaderboard sums these rows, so clamp them to what the server
        # has seen: correct answers are bounded by correctly settled free-play
        # attempts in the last 24 h that earlier score rows haven't used yet,
        # and a correct answer is worth at most 30 points (10 + 2 x combo<=10).
        # Client-correct answers the server settled neutral (read-aloud
        # practice without server ASR, a bounded number of judge mismatches)
        # still count for the history.
        total_questions = min(total_questions, 500)
        seen_row = db.execute(
            """SELECT COUNT(*) AS cnt, MIN(answered_at) AS first_at FROM question_attempts
               WHERE user_id = %s AND source = 'game'
                 AND (status = 'correct' OR (status = 'neutral' AND client_correct IS TRUE))
                 AND answered_at > now() - interval '24 hours'""",
            (session["user_id"],),
        ).fetchone()
        seen = seen_row["cnt"]
        used = db.execute(
            """SELECT COALESCE(SUM(correct_answers), 0) AS cnt FROM scores
               WHERE user_id = %s
                 AND (created_at AT TIME ZONE current_setting('TimeZone')) >= COALESCE(%s, now())""",
            (session["user_id"], seen_row["first_at"]),
        ).fetchone()["cnt"]
        correct_answers = max(0, min(correct_answers, total_questions, int(seen) - int(used)))
        score = min(score, 30 * correct_answers)
        combo_max = max(0, min(combo_max, correct_answers))
        score_row = db.execute(
            f"""INSERT INTO scores
               (user_id, grade, mode, score, combo_max, total_questions, correct_answers)
               VALUES (%s, %s, %s, %s, %s, %s, %s)
               RETURNING id, {_local_date_sql('created_at')} as source_date, created_at""",
            (session["user_id"], grade, mode, score, combo_max, total_questions, correct_answers),
        ).fetchone()
        wrong_items = data.get("wrong_items", [])
        if isinstance(wrong_items, list) and score_row:
            source_label = _source_label("game", grade=grade, mode=mode)
            for idx, item in enumerate(wrong_items):
                payload = _wrong_item_payload(item, fallback_grade=grade, fallback_mode=mode)
                event_key = f"score:{score_row['id']}:{idx}:{payload['character']}:{payload['mode']}"
                _insert_wrong_event(
                    db,
                    session["user_id"],
                    item,
                    source="game",
                    source_id=score_row["id"],
                    source_date=str(score_row["source_date"]),
                    source_label=source_label,
                    event_key=event_key,
                    fallback_grade=grade,
                    fallback_mode=mode,
                    created_at=score_row["created_at"],
                )
        db.commit()
        return jsonify({"ok": True})

    db = get_db()
    # Combine game scores and homework scores by date
    game_rows = db.execute(
        f"""SELECT {_local_date_sql('created_at')} as date,
                  SUM(total_questions) as total_questions,
                  SUM(correct_answers) as correct_answers,
                  SUM(score) as score
           FROM scores WHERE user_id = %s
           GROUP BY 1""",
        (session["user_id"],),
    ).fetchall()
    hw_rows = db.execute(
        """SELECT date,
                  SUM(total_questions) as total_questions,
                  SUM(correct_answers) as correct_answers,
                  0 as score
           FROM daily_assignments WHERE user_id = %s AND status = 'completed'
           GROUP BY date""",
        (session["user_id"],),
    ).fetchall()

    # Merge by date
    merged = {}
    for r in game_rows:
        d = str(r["date"])
        merged[d] = {"date": r["date"], "total_questions": r["total_questions"], "correct_answers": r["correct_answers"], "score": r["score"], "source": "游戏"}
    for r in hw_rows:
        d = str(r["date"])
        if d in merged:
            merged[d]["total_questions"] += r["total_questions"]
            merged[d]["correct_answers"] += r["correct_answers"]
            merged[d]["source"] = "游戏+作业"
        else:
            merged[d] = {"date": r["date"], "total_questions": r["total_questions"], "correct_answers": r["correct_answers"], "score": 0, "source": "作业"}

    wrong_event_rows = db.execute(
        """SELECT id, character, pinyin, words, grade, mode, source, source_id,
                  source_date, source_label, question, correct_answer,
                  user_answer, review_count, mastered, mastered_at, created_at
           FROM wrong_answer_events
           WHERE user_id = %s
           ORDER BY source_date DESC, created_at DESC, id DESC""",
        (session["user_id"],),
    ).fetchall()
    wrong_book = [dict(r) for r in wrong_event_rows]
    wrong_events_by_date = {}
    for item in wrong_book:
        wrong_events_by_date.setdefault(str(item["source_date"]), []).append(item)

    scores = []
    for d in sorted(merged.keys(), reverse=True)[:60]:
        entry = merged[d]
        events = wrong_events_by_date.get(d, [])
        diff = max(0, (entry.get("total_questions") or 0) - (entry.get("correct_answers") or 0))
        entry["wrong_items"] = events
        entry["traceable_wrong_count"] = len(events)
        entry["untraced_wrong_count"] = max(0, diff - len(events))
        entry["wrong_count"] = len(events) + entry["untraced_wrong_count"]
        entry["wrong_chars"] = [e["character"] for e in events]
        scores.append(entry)
    return jsonify({"scores": scores, "wrong_book": wrong_book})


@app.route("/history")
def history_page():
    if "user_id" not in session:
        return redirect(url_for("index"))
    return render_template("history.html", username=session["username"])


HANDWRITING_MAX_BYTES = 512 * 1024
HANDWRITING_MAX_STROKES = 80
HANDWRITING_MAX_POINTS = 2000      # per stroke
HANDWRITING_MAX_TOTAL_POINTS = 20000


def _is_number(v):
    # Finite JSON number (NaN fails the comparison). Timestamps are ~1.7e12.
    return isinstance(v, (int, float)) and not isinstance(v, bool) and -1e15 < v < 1e15


def _validate_handwriting_ink(data):
    """Return (width, height, ink) or raise ValueError with a message."""
    if not isinstance(data, dict):
        raise ValueError("请求格式不对")
    width, height = data.get("width"), data.get("height")
    if not (_is_number(width) and _is_number(height) and 10 <= width <= 2000 and 10 <= height <= 2000):
        raise ValueError("画布尺寸不对")
    strokes = data.get("strokes")
    if not isinstance(strokes, list) or not strokes or len(strokes) > HANDWRITING_MAX_STROKES:
        raise ValueError("笔画数据不对")
    ink = []
    total = 0
    for stroke in strokes:
        if not isinstance(stroke, list) or len(stroke) not in (2, 3):
            raise ValueError("笔画数据不对")
        n = len(stroke[0]) if isinstance(stroke[0], list) else -1
        if n < 1 or n > HANDWRITING_MAX_POINTS:
            raise ValueError("笔画数据不对")
        for part in stroke:
            if not isinstance(part, list) or len(part) != n or not all(_is_number(v) for v in part):
                raise ValueError("笔画数据不对")
        total += n
        if total > HANDWRITING_MAX_TOTAL_POINTS:
            raise ValueError("笔画数据太多")
        ink.append([list(part) for part in stroke])
    return width, height, ink


@app.route("/api/handwriting", methods=["POST"])
def handwriting():
    if "user_id" not in session and not _is_admin():
        return jsonify({"error": "登录已过期，请重新登录"}), 401
    if request.content_length is None or request.content_length > HANDWRITING_MAX_BYTES:
        return jsonify({"error": "笔画数据太多"}), 413
    # Several requests per submit (one per character cell, two per pinyin
    # cell with a tone mark), so the limit is generous per child.
    if _rate_limited(_rate_key("handwriting"), 120, 60):
        return jsonify({"error": "识别太频繁，请稍等一会儿再试"}), 429
    try:
        width, height, ink = _validate_handwriting_ink(request.get_json(silent=True))
    except ValueError as e:
        return jsonify({"error": str(e)}), 400
    payload = json.dumps({
        "input_type": 0,
        "requests": [{
            "writing_guide": {"width": width, "height": height},
            "ink": ink,
            "language": "zh",
        }],
    }).encode()
    req = urllib.request.Request(
        "https://inputtools.google.com/request?itc=zh-t-i0-handwrit&app=translate",
        data=payload,
        headers={"Content-Type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=5) as resp:
            result = json.loads(resp.read())
        return jsonify(result)
    except Exception:
        return jsonify({"error": "识别失败"}), 502


def _streak_columns_for_mode(mode: str):
    is_writing = mode == "dictation_handwrite"
    if is_writing:
        return "writing_streak", "writing_coins_awarded", True
    return "recognition_streak", "recognition_coins_awarded", False


@app.route("/api/recognition/report", methods=["POST"])
def recognition_report_api():
    """Send a handwriting/recognition issue report to the administrator."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    if _rate_limited(f"recognition_report:{session['user_id']}", 8, 300):
        return jsonify({"error": "提交过于频繁，请稍后再试"}), 429

    data = _json_body()
    username = session.get("username", "")
    subject = "识别错误报告"
    message = "\n".join([
        "用户报告作业识别可能出错。",
        f"用户: {username}",
        f"来源: {data.get('source', '')}",
        f"年级/册: {data.get('grade', '')}",
        f"模式: {data.get('mode', '')}",
        f"题目: {data.get('question', '')}",
        f"正确答案: {data.get('expected', '')}",
        f"识别结果/用户答案: {data.get('recognized', '')}",
        f"作业ID: {data.get('assignment_id', '')}",
        f"题号: {data.get('question_index', '')}",
        f"连击类型: {data.get('streak_type', '')}",
        f"更正前连击: {data.get('previous_streak', '')}",
        "",
        "请在管理员页面或学生当前页面确认后处理。",
    ])

    image_attachment = None
    image_error = ""
    if data.get("image"):
        image_attachment, image_error = _parse_contact_image(data.get("image"))
        if image_error:
            return jsonify({"error": image_error}), 400

    ok, err = _send_contact_email(username, "", subject, message, image_attachment=image_attachment)
    db = get_db()
    db.execute(
        """INSERT INTO contact_messages
                (user_id, username, reply_email, subject, message,
                 image_name, image_mime, image_data, email_sent, email_error)
           VALUES (%s, %s, '', %s, %s, %s, %s, %s, %s, %s)""",
        (
            session["user_id"], username, subject, message,
            image_attachment["filename"] if image_attachment else "",
            image_attachment["mime"] if image_attachment else "",
            image_attachment["data"] if image_attachment else "",
            1 if ok else 0, "" if ok else err,
        ),
    )
    db.commit()
    return jsonify({"ok": True, "email_sent": ok})


CORRECTION_WINDOW_HOURS = 24


@app.route("/api/recognition/correct", methods=["POST"])
def recognition_correct_api():
    """Admin-authorized correction of a mis-recognised answer.

    Body: {attempt_id, admin_password}. Only the user's own attempt, answered
    within 24 h and not corrected before. If that answer reset the streak it
    must be the most recent reset of that streak type; the streak is then
    restored from server records (streak_before + 1 + streak gained since),
    paying only the milestones not paid yet. Client streak numbers are ignored.
    """
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    user_id = session["user_id"]
    if _rate_limited(f"recognition_correct:{user_id}", 10, 300) or _admin_password_rate_limited():
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    if not _verify_admin_password(_string_value(data.get("admin_password", ""))):
        _admin_password_failed()
        return jsonify({"error": "管理员密码错误"}), 401
    attempt_id = _parse_attempt_id(data.get("attempt_id"))
    if not attempt_id:
        return jsonify({"error": STALE_CLIENT_MESSAGE}), 400

    db = get_db()
    user = db.execute(
        """SELECT id, coins, recognition_streak, writing_streak,
                  recognition_coins_awarded, writing_coins_awarded
           FROM users WHERE id = %s FOR UPDATE""",
        (user_id,),
    ).fetchone()
    if not user:
        db.rollback()
        return jsonify({"error": "用户不存在"}), 404
    att = db.execute(
        "SELECT * FROM question_attempts WHERE id = %s AND user_id = %s FOR UPDATE",
        (attempt_id, user_id),
    ).fetchone()
    if not att:
        db.rollback()
        return jsonify({"error": "题目记录不存在，请刷新页面"}), 404
    if att["corrected"]:
        db.rollback()
        return jsonify({"error": "这道题已经更正过了"}), 409
    if att["status"] not in ("wrong", "unanswered", "skipped"):
        db.rollback()
        return jsonify({"error": "这道题没有被判错，无需更正"}), 400
    answered_at = att["answered_at"]
    if not answered_at or answered_at < datetime.now(APP_TZ) - timedelta(hours=CORRECTION_WINDOW_HOURS):
        db.rollback()
        return jsonify({"error": "只能更正24小时内的题目"}), 400

    streak_type = att["streak_type"] if att["streak_type"] in _STREAK_COLS else "recognition"
    streak_col, awarded_col, unanswered_col = _STREAK_COLS[streak_type]
    is_writing = streak_type == "writing"
    current_streak = user[streak_col] or 0
    current_awarded = user[awarded_col] or 0
    coins_delta = 0
    target_streak = current_streak
    target_awarded = current_awarded

    if att["streak_effect"] == "reset":
        latest = db.execute(
            """SELECT id FROM question_attempts
               WHERE user_id = %s AND streak_type = %s AND streak_effect = 'reset'
               ORDER BY answered_at DESC, id DESC LIMIT 1""",
            (user_id, att["streak_type"]),
        ).fetchone()
        if not latest or latest["id"] != att["id"]:
            db.rollback()
            return jsonify({"error": "只能更正最近一次中断连击的题目"}), 400
        streak_before = att["streak_before"] or 0
        awarded_before = att["awarded_before"] or 0
        target_streak = streak_before + 1 + current_streak
        target_awarded = calc_streak_coins(target_streak, is_writing, db)
        # Coins already paid for this climb: awarded_before (before the reset)
        # plus current_awarded (since the reset).
        coins_delta = max(0, target_awarded - awarded_before - current_awarded)
        db.execute(
            psycopg.sql.SQL(
                "UPDATE users SET {streak} = %s, {awarded} = %s, {unanswered} = 0, coins = coins + %s WHERE id = %s"
            ).format(
                streak=psycopg.sql.Identifier(streak_col),
                awarded=psycopg.sql.Identifier(awarded_col),
                unanswered=psycopg.sql.Identifier(unanswered_col),
            ),
            (target_streak, target_awarded, coins_delta, user_id),
        )
        if coins_delta:
            db.execute(
                "INSERT INTO coin_transactions (user_id, amount, source, mode, grade, details) VALUES (%s, %s, 'admin', %s, %s, %s)",
                (
                    user_id, coins_delta, att["mode"], att["grade"],
                    f"识别错误更正 · 连击恢复到 {target_streak} · 题#{att['id']}",
                ),
            )

    note = ",".join(n for n in [att["note"] or "", "corrected"] if n)
    db.execute(
        """UPDATE question_attempts
           SET corrected = TRUE, status = 'correct', server_correct = TRUE, note = %s,
               meta = COALESCE(meta, '{}'::jsonb) || %s
           WHERE id = %s""",
        (note, Jsonb({"corrected_at": datetime.now(APP_TZ).isoformat(),
                      "restored_streak": target_streak, "correction_coins": coins_delta}), att["id"]),
    )

    char, _pinyin = _attempt_char_pinyin(dict(att["expected"] or {}, mode=att["mode"]))
    if char:
        db.execute(
            """DELETE FROM wrong_answers
               WHERE id IN (
                 SELECT id FROM wrong_answers
                 WHERE user_id = %s AND character = %s AND mode = %s
                   AND created_at >= ((%s::timestamptz AT TIME ZONE current_setting('TimeZone')) - interval '1 hour')
                 ORDER BY created_at DESC LIMIT 3
               )""",
            (user_id, char, att["mode"], att["created_at"]),
        )

    coins_row = db.execute("SELECT coins FROM users WHERE id = %s", (user_id,)).fetchone()
    db.commit()
    return jsonify({
        "ok": True,
        "attempt_id": att["id"],
        "attempt_status": "correct",
        "streak_type": streak_type,
        "streak": target_streak,
        "coins": coins_row["coins"] if coins_row else user["coins"] + coins_delta,
        "coins_earned": coins_delta,
        "coins_awarded": target_awarded,
        "streak_restored": att["streak_effect"] == "reset",
        "character": char,
        "mode": att["mode"],
    })


_WRONG_PINYIN_RE = re.compile(r"^[a-zA-Z\u00c0-\u024f\u01cd-\u01dc\u0300-\u036f ]*$")


@app.route("/api/wrong_answers", methods=["GET", "POST"])
def wrong_answers_api():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401

    if request.method == "POST":
        data = _json_body()
        character = _string_value(data.get("character")).strip()
        pinyin = _string_value(data.get("pinyin")).strip()
        grade = _string_value(data.get("grade")).strip()
        mode = _string_value(data.get("mode")).strip()
        words = _string_value(data.get("words"))
        if (not character or len(character) > 12 or not _HAN_ONLY_RE.match(character)
                or len(pinyin) > 60 or not _WRONG_PINYIN_RE.match(pinyin)
                or len(grade) > 20 or mode not in MODE_LABELS
                or len(words) > 200 or any(c in words for c in "<>")):
            return jsonify({"error": "无效的请求数据"}), 400
        db = get_db()
        if mode != "dictation_handwrite":
            words = _recognition_word_hint(character, pinyin, grade, words)
        db.execute(
            "INSERT INTO wrong_answers (user_id, character, pinyin, words, grade, mode) VALUES (%s, %s, %s, %s, %s, %s)",
            (session["user_id"], character, pinyin, words, grade, mode),
        )
        db.commit()
        return jsonify({"ok": True})

    date = request.args.get("date")
    review_type = request.args.get("type", "all")
    review_count = request.args.get("review_count", "all")
    db = get_db()
    clauses = ["user_id = %s", "mastered = 0"]
    params = [session["user_id"]]
    if date:
        clauses.append("source_date = %s")
        params.append(date)
    if review_type == "writing":
        clauses.append("(mode = 'dictation_handwrite' OR source_label LIKE %s)")
        params.append("%写字%")
    elif review_type == "recognition":
        clauses.append("NOT (mode = 'dictation_handwrite' OR source_label LIKE %s)")
        params.append("%写字%")
    if review_count in ("0", "1", "2"):
        clauses.append("review_count = %s")
        params.append(int(review_count))

    rows = db.execute(
        f"""SELECT id AS event_id, character, pinyin, words, grade, mode,
                   review_count, source_date AS date, source_label, question,
                   correct_answer
            FROM wrong_answer_events
            WHERE {' AND '.join(clauses)}
            ORDER BY review_count ASC, source_date DESC, created_at DESC, id DESC""",
        tuple(params),
    ).fetchall()
    results = [dict(r) for r in rows]
    for item in results:
        if item.get("mode") != "dictation_handwrite":
            item_words = _recognition_word_hint(
                item.get("character", ""), item.get("pinyin", ""),
                item.get("grade", ""), item.get("words", ""),
            )
            item["words"] = item_words
            _add_recognition_context(
                item, item.get("character", ""), item.get("pinyin", ""),
                item.get("grade", ""), 0, item_words,
            )
        else:
            _add_dictation_homophone_hint(
                item, item.get("character", ""), item.get("pinyin", ""),
            )
    return jsonify({"wrong_answers": results})


@app.route("/api/review_question", methods=["POST"])
def review_question():
    """Generate a question for a specific wrong-answer item, using its original mode."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    if _rate_limited(_rate_key("review_question"), 300, 600):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    payload, error = _build_review_question(data)
    if error:
        return jsonify({"error": error}), 400
    db = get_db()
    _issue_attempt(db, session["user_id"], payload, source="review", grade=_string_value(data.get("grade", "")))
    db.commit()
    return jsonify(payload)


@app.route("/api/review_questions", methods=["POST"])
def review_questions_batch():
    """Batch version for the in-page 订正 review: {items: [{character, pinyin,
    words, grade, mode}, ...]} -> {questions: [...]} (same order; an item
    that cannot be built is returned as {error, index})."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    if _rate_limited(_rate_key("review_questions"), 30, 600):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = request.get_json(force=True, silent=True)
    items = data.get("items") if isinstance(data, dict) else None
    if not isinstance(items, list):
        return jsonify({"error": "参数错误"}), 400
    db = get_db()
    questions = []
    for idx, item in enumerate(items[:200]):
        if not isinstance(item, dict):
            questions.append({"error": "参数错误", "index": idx})
            continue
        payload, error = _build_review_question(item)
        if error:
            questions.append({"error": error, "index": idx})
            continue
        _issue_attempt(db, session["user_id"], payload, source="review",
                       grade=_string_value(item.get("grade", "")), question_index=idx)
        payload["grade"] = _string_value(item.get("grade", ""))
        questions.append(payload)
    db.commit()
    return jsonify({"questions": questions, "streak_counted": False, "streak_message": REVIEW_STREAK_MESSAGE})


def _build_review_question(data):
    """Return (question_payload, error_message) for one wrong-answer item."""
    character = _string_value(data.get("character", ""))
    pinyin = _string_value(data.get("pinyin", ""))
    words = _string_value(data.get("words", ""))
    grade = _string_value(data.get("grade", ""))
    mode = _string_value(data.get("mode", "char_to_pinyin"))
    question_mode = "dictation_handwrite" if mode == "dictation_handwrite" else "pinyin_typing"
    words = _recognition_word_hint(character, pinyin, grade, words)

    char_list = CHARACTERS.get(grade, [])
    if len(char_list) < 4:
        return None, "年级数据不足"

    # Build a "correct" entry compatible with _pick_distractors
    correct = {"char": character, "pinyin": pinyin, "words": words.split("、") if words else []}
    # For multi-char questions the single-char CHARACTERS pool has no
    # length-matching candidates. Augment with multi-char 词语 from WORDS
    # (and, failing that, from all grades) so _pick_distractors can satisfy
    # the 字数匹配 constraint.
    if len(character) > 1:
        others = []
        for w in WORDS.get(grade, []):
            if w["word"] != character and len(w["word"]) == len(character):
                others.append({"char": w["word"], "pinyin": w["pinyin"], "words": []})
        if len(others) < 4:
            for g, ws in WORDS.items():
                if g == grade:
                    continue
                for w in ws:
                    if w["word"] != character and len(w["word"]) == len(character):
                        others.append({"char": w["word"], "pinyin": w["pinyin"], "words": []})
    else:
        others = [c for c in char_list if c["char"] != character]

    if question_mode == "pinyin_typing":
        resp = {
            "mode": question_mode, "question": character, "answer": pinyin,
            "word_hint": words, "display_char": character,
            "display_pinyin": pinyin,
        }
        if character in MULTI_PINYIN:
            resp["is_polyphonic"] = True
            cw = _find_context_word(character, pinyin, grade, 0)
            if not cw and words:
                cw = words.split("、")[0]
            if cw:
                resp["context_word"] = cw
        return resp, ""

    if question_mode == "pinyin_to_char":
        distractors = _pick_distractors(correct, others, key="char")
        options = [character] + [d["char"] for d in distractors]
        random.shuffle(options)
        return {
            "mode": question_mode, "question": pinyin, "options": options,
            "correct_index": options.index(character),
            "answer": character, "word_hint": words,
        }, ""

    if question_mode == "listen_to_char":
        tts_text = _listen_tts_text(character, pinyin, grade)
        if not tts_text:
            return None, "该字暂不支持听音题"
        resp = _listen_question_payload(correct, others, grade, tts_text)
        resp["word_hint"] = words
        return resp, ""

    if question_mode == "dictation_handwrite":
        payload = {"mode": question_mode, "question": pinyin, "answer": character}
        if _pinyin_has_other_word(pinyin, character):
            hint = HOMOPHONE_HINTS.get(character)
            if hint:
                payload["homophone_hint"] = hint
        return payload, ""

    return None, f"Unknown mode: {mode}"


REVIEW_MASTERY_DAYS = 3


@app.route("/api/review_done", methods=["POST"])
def review_done():
    """Mark a wrong-book event as reviewed after a correct answer."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401

    data = _json_body()
    event_id = data.get("event_id")
    character = _string_value(data.get("character", ""))
    mode = _string_value(data.get("mode", ""))
    db = get_db()

    if event_id:
        event_id = _int_or(event_id, 0)
        if not (0 < event_id < 2**31):
            return jsonify({"error": "错题不存在"}), 404
        today = _today()
        row = db.execute(
            """SELECT id, review_count, mastered, last_reviewed_on FROM wrong_answer_events
               WHERE id = %s AND user_id = %s FOR UPDATE""",
            (event_id, session["user_id"]),
        ).fetchone()
        if not row:
            return jsonify({"error": "错题不存在"}), 404
        count = row["review_count"] or 0
        # Mastery needs correct reviews on REVIEW_MASTERY_DAYS different days:
        # repeating the same word several times on one day counts once.
        if row["mastered"] or (row["last_reviewed_on"] is not None and row["last_reviewed_on"] >= today):
            db.commit()
            return jsonify({
                "ok": True, "review_count": count, "mastered": bool(row["mastered"]),
                "counted": False, "already_reviewed_today": not row["mastered"],
                "message": "已经掌握啦" if row["mastered"] else "今天已经复习过这个字/词啦，明天再来巩固",
            })
        next_count = count + 1
        if next_count >= REVIEW_MASTERY_DAYS:
            db.execute(
                """UPDATE wrong_answer_events
                   SET review_count = %s, mastered = 1, last_reviewed_on = %s,
                       mastered_at = COALESCE(mastered_at, CURRENT_TIMESTAMP)
                   WHERE id = %s""",
                (next_count, today, event_id),
            )
        else:
            db.execute(
                "UPDATE wrong_answer_events SET review_count = %s, last_reviewed_on = %s WHERE id = %s",
                (next_count, today, event_id),
            )
        db.commit()
        return jsonify({"ok": True, "review_count": next_count,
                        "mastered": next_count >= REVIEW_MASTERY_DAYS, "counted": True})

    # Backward-compatible path for older open wrong-answer records.
    db.execute(
        "DELETE FROM wrong_answers WHERE user_id = %s AND character = %s AND mode = %s",
        (session["user_id"], character, mode),
    )
    db.commit()

    return jsonify({"ok": True})


@app.route("/api/mastered_words")
def mastered_words_api():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    rows = db.execute(
        f"""SELECT character, pinyin, words, grade, mode, review_count,
                  source_date AS date, {_local_date_sql('mastered_at')} as mastered_date
           FROM wrong_answer_events
           WHERE user_id = %s AND mastered = 1
           ORDER BY mastered_at DESC, id DESC""",
        (session["user_id"],),
    ).fetchall()
    items = [dict(r) for r in rows]
    for item in items:
        if item.get("mode") != "dictation_handwrite":
            item["words"] = _recognition_word_hint(
                item.get("character", ""), item.get("pinyin", ""),
                item.get("grade", ""), item.get("words", ""),
            )
    return jsonify({"mastered_words": items})


@app.route("/review")
def review_page():
    if "user_id" not in session:
        return redirect(url_for("index"))
    return render_template("review.html", username=session["username"])


@app.route("/api/leaderboard")
def leaderboard():
    mode = request.args.get("mode", "")
    db = get_db()
    if mode:
        rows = db.execute(
            """SELECT u.username,
                      SUM(s.score) as total_score,
                      SUM(s.correct_answers) as total_correct,
                      SUM(s.total_questions) as total_questions
               FROM scores s
               JOIN users u ON s.user_id = u.id
               WHERE s.mode = %s
               GROUP BY s.user_id, u.username
               ORDER BY total_score DESC
               LIMIT 50""",
            (mode,),
        ).fetchall()
    else:
        rows = db.execute(
            """SELECT u.username,
                      SUM(s.score) as total_score,
                      SUM(s.correct_answers) as total_correct,
                      SUM(s.total_questions) as total_questions
               FROM scores s
               JOIN users u ON s.user_id = u.id
               GROUP BY s.user_id, u.username
               ORDER BY total_score DESC
               LIMIT 50""",
        ).fetchall()

    result = []
    for i, r in enumerate(rows):
        d = dict(r)
        d["rank"] = i + 1
        d["accuracy"] = round(d["total_correct"] / d["total_questions"] * 100) if d["total_questions"] > 0 else 0
        result.append(d)

    my_rank = None
    if "user_id" in session:
        for r in result:
            if r["username"] == session["username"]:
                my_rank = r
                break

    return jsonify({"leaderboard": result, "my_rank": my_rank})


@app.route("/api/grades")
def grades():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    grade_list = list(CHARACTERS.keys())
    return jsonify({"grades": grade_list})


@app.route("/api/lessons")
def lessons_api():
    """Return lesson/unit structure for a grade (if available)."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    grade = request.args.get("grade", "")
    grade_lessons = LESSON_DATA.get(grade)
    if not grade_lessons:
        return jsonify({"has_lessons": False})

    units = UNIT_MAP.get(grade, {})
    # Build lesson list with content counts
    lesson_list = []
    for ln in sorted(grade_lessons.keys()):
        ld = grade_lessons[ln]
        lesson_list.append({
            "lesson": ln,
            "shizi_count": len(ld.get("识字", [])),
            "ciyu_count": len(ld.get("词语", [])),
        })

    unit_list = [{"name": name, "lessons": lns}
                 for name, lns in units.items()]

    return jsonify({
        "has_lessons": True,
        "lessons": lesson_list,
        "units": unit_list,
    })


_STALE_ATTEMPT_PRUNE_SECONDS = 6 * 60 * 60
_stale_attempt_prune_state = {"at": 0.0}
_SUPERSEDE_SETTLE_MAX = 20


def _prune_stale_attempts(db):
    """Drop never-answered free-play/preview/review attempts older than three
    days (also done at startup); runs at most every few hours per process."""
    now = _time_mod.time()
    if now - _stale_attempt_prune_state["at"] < _STALE_ATTEMPT_PRUNE_SECONDS:
        return
    _stale_attempt_prune_state["at"] = now
    db.execute(
        """DELETE FROM question_attempts
           WHERE status = 'issued' AND source IN ('game', 'preview', 'review')
             AND created_at < now() - interval '3 days'"""
    )
    db.commit()


def _reuse_or_supersede_game_attempts(db, user_id, grade, mode, lesson_key):
    """At most one free-play question is open per user. A displayed question
    must be answered: reloading, a second tab or killing the app hands back
    the same open question (same mode/grade/lessons) instead of a fresh one,
    and any other open question is settled as unanswered (an abandoned
    counted question breaks the streak, exactly like an in-app exit).
    Returns (payload_to_reuse_or_None, last_settle_result_or_None)."""
    rows = db.execute(
        """SELECT id, mode, grade, expected, meta FROM question_attempts
           WHERE user_id = %s AND source = 'game' AND status = 'issued'
           ORDER BY id DESC""",
        (user_id,),
    ).fetchall()
    db.commit()
    if not rows:
        return None, None
    keep = None
    newest = rows[0]
    meta = newest["meta"] if isinstance(newest["meta"], dict) else {}
    if (newest["mode"] == mode and newest["grade"] == grade
            and meta.get("lessons", "") == lesson_key and isinstance(meta.get("payload"), dict)):
        keep = newest
    others = [r for r in rows if keep is None or r["id"] != keep["id"]]
    last = None
    for row in others[:_SUPERSEDE_SETTLE_MAX]:
        outcome = "unanswered"
        row_meta = row["meta"] if isinstance(row["meta"], dict) else {}
        if "payload" not in row_meta:
            outcome = "neutral"  # issued before this rule existed: no penalty
        elif row["mode"] == "read_aloud" and not _read_aloud_attempt_gradable(row["expected"]):
            outcome = "neutral"
        result = _settle_attempt(db, user_id, row["id"], outcome=outcome, note="superseded")
        if result.get("attempt_status") and (last is None or result.get("streak_broken")):
            last = result
    extra = [r["id"] for r in others[_SUPERSEDE_SETTLE_MAX:]]
    if extra:
        # Only scripted clients pile up this many; one reset above suffices.
        db.execute(
            """UPDATE question_attempts
               SET status = 'unanswered', answered_at = now(), streak_effect = 'none',
                   coin_eligible = FALSE, note = 'superseded'
               WHERE user_id = %s AND id = ANY(%s) AND status = 'issued'""",
            (user_id, extra),
        )
        db.commit()
    payload = None
    if keep is not None:
        payload = dict(meta["payload"])
        payload["attempt_id"] = keep["id"]
        payload["resumed"] = True
    return payload, last


def _superseded_summary(result):
    if not result:
        return None
    keys = ("attempt_id", "attempt_status", "streak_effect", "streak_type", "mode",
            "streak", "coins", "coins_awarded", "streak_broken", "recognition_streak",
            "writing_streak", "note")
    return {k: result.get(k) for k in keys}


@app.route("/api/question")
def question():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    stale = _stale_client_response()
    if stale:
        return stale
    if _rate_limited(_rate_key("question"), 600, 600):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    grade = request.args.get("grade", "一年级上")
    mode = request.args.get("mode", "char_to_pinyin")
    lesson = request.args.get("lesson", "")  # e.g. "5" or "1,2,3,4" for unit
    unit = request.args.get("unit", "")      # e.g. "第一单元"

    if grade not in CHARACTERS:
        return jsonify({"error": f"Unknown grade: {grade}"}), 400

    # Determine lesson list if filtering
    lesson_nums = []
    if unit and grade in UNIT_MAP:
        lesson_nums = UNIT_MAP[grade].get(unit, [])
    elif lesson:
        lesson_nums = [int(x) for x in lesson.split(",") if x.strip().isdigit()]

    user_id = session["user_id"]
    db = get_db()
    _prune_stale_attempts(db)
    lesson_key = f"{unit}#" + ",".join(str(n) for n in lesson_nums)
    reused, superseded = _reuse_or_supersede_game_attempts(db, user_id, grade, mode, lesson_key)
    if reused is not None:
        if superseded:
            reused["superseded"] = _superseded_summary(superseded)
        return jsonify(reused)

    # Optional "avoid" list (answers separated by "|") lets the client ask
    # for an unseen question in one request instead of up to 8.
    avoid = {a for a in request.args.get("avoid", "").split("|")[:500] if a}
    result = None
    for _ in range(8 if avoid else 1):
        if lesson_nums:
            result = _generate_lesson_question(grade, mode, lesson_nums)
        else:
            result = _generate_question(grade, mode)
        if "error" in result:
            return jsonify(result), 400
        if (result.get("answer") or result.get("question")) not in avoid:
            break
    if mode == "read_aloud":
        result = _prefer_gradable_read_aloud(
            result, avoid,
            lambda: (_generate_lesson_question(grade, mode, lesson_nums) if lesson_nums
                     else _generate_question(grade, mode)),
        )

    payload = {k: v for k, v in result.items() if k != "attempt_id"}
    _issue_attempt(db, user_id, result, source="game", grade=grade,
                   meta={"payload": payload, "lessons": lesson_key})
    db.commit()
    if superseded:
        result = dict(result, superseded=_superseded_summary(superseded))
    return jsonify(result)


# --- Admin routes ---

@app.route("/api/admin/login", methods=["POST"])
def admin_login():
    if _failure_limited(f"admin_login:{_client_ip()}", 5, 300):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = _json_body()
    if not data:
        return jsonify({"error": "无效的请求数据"}), 400
    if not (ADMIN_PASSWORD_HASH or _legacy_admin_pw):
        return jsonify({"error": "管理员认证未配置"}), 500
    if _admin_password_rate_limited():
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    if not _verify_admin_password(_string_value(data.get("password", ""))):
        _record_failure(f"admin_login:{_client_ip()}", 300)
        _admin_password_failed()
        return jsonify({"error": "管理员密码错误"}), 401
    session["is_admin"] = True
    session["admin_at"] = _time_mod.time()
    return jsonify({"ok": True, "expires_in": ADMIN_SESSION_SECONDS})


@app.route("/api/admin/logout", methods=["POST"])
def admin_logout():
    session.pop("is_admin", None)
    session.pop("admin_at", None)
    return jsonify({"ok": True})


@app.route("/api/admin/check")
def admin_check():
    is_admin = _is_admin()
    remaining = 0
    if is_admin:
        remaining = max(0, int(ADMIN_SESSION_SECONDS - (_time_mod.time() - float(session.get("admin_at") or 0))))
    return jsonify({"is_admin": is_admin, "expires_in": remaining})


@app.route("/api/admin/items", methods=["GET"])
def admin_items():
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    db = get_db()
    return jsonify({"items": _get_exchange_packages(db)})


@app.route("/api/admin/users")
def admin_users():
    """Return all registered users with summary stats."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    users = db.execute(
        """SELECT u.id, u.username, u.coins, u.game_minutes, u.created_at,
                  COALESCE(SUM(s.score), 0) as total_score,
                  COALESCE(SUM(s.total_questions), 0) as total_questions,
                  COALESCE(SUM(s.correct_answers), 0) as correct_answers
           FROM users u
           LEFT JOIN scores s ON u.id = s.user_id
           GROUP BY u.id
           ORDER BY total_score DESC"""
    ).fetchall()

    result = []
    for u in users:
        d = dict(u)
        d["accuracy"] = round(d["correct_answers"] / d["total_questions"] * 100) if d["total_questions"] > 0 else 0
        # Count wrong answers
        wa = db.execute("SELECT COUNT(*) as cnt FROM wrong_answers WHERE user_id = %s", (u["id"],)).fetchone()
        d["wrong_count"] = wa["cnt"]
        # Count mastered
        ma = db.execute("SELECT COUNT(*) as cnt FROM wrong_answer_events WHERE user_id = %s AND mastered = 1", (u["id"],)).fetchone()
        d["mastered_count"] = ma["cnt"]
        result.append(d)

    return jsonify({"users": result})


@app.route("/api/admin/user/<int:user_id>/details")
def admin_user_details(user_id):
    """Return detailed history for a specific user."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    user = db.execute(
        """SELECT id, username, coins, game_minutes,
                  recognition_streak, writing_streak,
                  recognition_coins_awarded, writing_coins_awarded,
                  created_at,
                  COALESCE(parent_password_hash, '') <> '' AS has_parent_password
           FROM users WHERE id = %s""",
        (user_id,),
    ).fetchone()
    if not user:
        return jsonify({"error": "用户不存在"}), 404

    # Score history grouped by date
    scores = db.execute(
        f"""SELECT {_local_date_sql('created_at')} as date, grade, mode,
                  SUM(total_questions) as total_questions,
                  SUM(correct_answers) as correct_answers,
                  SUM(score) as score
           FROM scores WHERE user_id = %s
           GROUP BY {_local_date_sql('created_at')}, grade, mode
           ORDER BY date DESC LIMIT 200""",
        (user_id,),
    ).fetchall()

    # Wrong answers
    wrong_answers = db.execute(
        f"""SELECT character, pinyin, words, grade, mode, review_count, {_local_date_sql('created_at')} as date
           FROM wrong_answers WHERE user_id = %s
           ORDER BY created_at DESC""",
        (user_id,),
    ).fetchall()

    # Mastered words
    mastered = db.execute(
        f"""SELECT character, pinyin, words, grade, mode, {_local_date_sql('mastered_at')} as mastered_date
           FROM wrong_answer_events WHERE user_id = %s AND mastered = 1
           ORDER BY mastered_at DESC, id DESC""",
        (user_id,),
    ).fetchall()

    # Coin transactions — totals by source + per-day breakdown
    coin_totals = db.execute(
        """SELECT source,
                  COALESCE(SUM(CASE WHEN amount > 0 THEN amount ELSE 0 END), 0) as earned,
                  COALESCE(SUM(CASE WHEN amount < 0 THEN -amount ELSE 0 END), 0) as spent
           FROM coin_transactions WHERE user_id = %s GROUP BY source""",
        (user_id,),
    ).fetchall()
    coin_daily = db.execute(
        f"""SELECT {_local_date_sql('created_at')} as date, source,
                  COALESCE(SUM(amount), 0) as net,
                  COALESCE(SUM(CASE WHEN amount > 0 THEN amount ELSE 0 END), 0) as earned,
                  COALESCE(SUM(CASE WHEN amount < 0 THEN -amount ELSE 0 END), 0) as spent
           FROM coin_transactions WHERE user_id = %s
           GROUP BY {_local_date_sql('created_at')}, source
           ORDER BY date DESC LIMIT 200""",
        (user_id,),
    ).fetchall()
    coin_recent = db.execute(
        """SELECT amount, source, mode, grade, details, created_at
           FROM coin_transactions WHERE user_id = %s
           ORDER BY created_at DESC LIMIT 50""",
        (user_id,),
    ).fetchall()
    exchange_recent = db.execute(
        """SELECT exchange_date, coins, minutes, created_at
           FROM exchange_records WHERE user_id = %s
           ORDER BY exchange_date DESC, created_at DESC, id DESC LIMIT 100""",
        (user_id,),
    ).fetchall()
    game_usage_recent = db.execute(
        """SELECT id, usage_date, minutes, purpose, source_exchange_id, created_at
           FROM game_usage_records WHERE user_id = %s
             AND voided_at IS NULL
           ORDER BY usage_date DESC, created_at DESC, id DESC LIMIT 100""",
        (user_id,),
    ).fetchall()

    return jsonify({
        "user": dict(user),
        "scores": [dict(r) for r in scores],
        "wrong_answers": [dict(r) for r in wrong_answers],
        "mastered": [dict(r) for r in mastered],
        "coin_totals": [dict(r) for r in coin_totals],
        "coin_daily": [dict(r) for r in coin_daily],
        "coin_recent": [dict(r) for r in coin_recent],
        "exchange_recent": [dict(r) for r in exchange_recent],
        "game_usage_recent": [dict(r) for r in game_usage_recent],
    })


@app.route("/api/admin/user/<int:user_id>/coins", methods=["POST"])
def admin_adjust_user_coins(user_id):
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    data = _json_body()
    try:
        target_coins = int(data.get("coins"))
    except (TypeError, ValueError):
        return jsonify({"error": "请输入有效的金币数"}), 400
    if target_coins < 0:
        return jsonify({"error": "金币数不能小于 0"}), 400
    reason = (data.get("reason") or "管理员手动调整").strip()[:200]

    db = get_db()
    user = db.execute("SELECT coins FROM users WHERE id = %s FOR UPDATE", (user_id,)).fetchone()
    if not user:
        return jsonify({"error": "用户不存在"}), 404
    delta = target_coins - (user["coins"] or 0)
    db.execute("UPDATE users SET coins = %s WHERE id = %s", (target_coins, user_id))
    if delta:
        db.execute(
            "INSERT INTO coin_transactions (user_id, amount, source, details) VALUES (%s, %s, 'admin', %s)",
            (user_id, delta, f"{reason} · 余额调整为 {target_coins}"),
        )
    db.commit()
    return jsonify({"ok": True, "coins": target_coins, "delta": delta})


@app.route("/api/admin/user/<int:user_id>/streaks", methods=["POST"])
def admin_adjust_user_streaks(user_id):
    """Overwrite a user's coin streak counters after admin-verified issues."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    data = _json_body()
    try:
        recognition_streak = int(data.get("recognition_streak"))
        writing_streak = int(data.get("writing_streak"))
    except (TypeError, ValueError):
        return jsonify({"error": "请输入有效的连击数"}), 400
    if recognition_streak < 0 or writing_streak < 0:
        return jsonify({"error": "连击数不能小于 0"}), 400

    db = get_db()
    user = db.execute("SELECT id FROM users WHERE id = %s", (user_id,)).fetchone()
    if not user:
        return jsonify({"error": "用户不存在"}), 404

    recognition_awarded = calc_streak_coins(recognition_streak, False, db)
    writing_awarded = calc_streak_coins(writing_streak, True, db)
    row = db.execute(
        """UPDATE users
           SET recognition_streak = %s,
               recognition_coins_awarded = %s,
               recognition_unanswered_exits = 0,
               writing_streak = %s,
               writing_coins_awarded = %s,
               writing_unanswered_exits = 0
           WHERE id = %s
           RETURNING recognition_streak, recognition_coins_awarded,
                     writing_streak, writing_coins_awarded""",
        (recognition_streak, recognition_awarded, writing_streak, writing_awarded, user_id),
    ).fetchone()
    db.commit()
    return jsonify({"ok": True, "streaks": dict(row)})


@app.route("/api/admin/user/<int:user_id>/parent_password/reset", methods=["POST"])
def admin_reset_parent_password(user_id):
    """Clear a forgotten parent password. The parent then sets a new one on
    /parent with the child's username and login password (first-time setup)."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403
    db = get_db()
    row = db.execute(
        "UPDATE users SET parent_password_hash = '' WHERE id = %s RETURNING id",
        (user_id,),
    ).fetchone()
    if not row:
        db.rollback()
        return jsonify({"error": "用户不存在"}), 404
    db.commit()
    return jsonify({"ok": True})


@app.route("/admin/user/<int:user_id>/wrong")
def admin_user_wrong_page(user_id):
    """Full-page view of a user's wrong answers (admin only)."""
    if not _is_admin():
        return redirect(url_for("index"))
    db = get_db()
    user = db.execute("SELECT username FROM users WHERE id = %s", (user_id,)).fetchone()
    if not user:
        return redirect(url_for("index"))
    return render_template("admin_wrong.html", user_id=user_id, username=user["username"])


@app.route("/api/admin/settings", methods=["GET", "POST"])
def admin_settings():
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    if request.method == "POST":
        data = request.get_json(force=True, silent=True)
        if not data:
            return jsonify({"error": "无效的请求数据"}), 400

        if "coin_rules" in data:
            rules = data["coin_rules"]
            if not isinstance(rules, dict):
                return jsonify({"error": "规则格式错误"}), 400
            # Validate structure: streak >= 1 strictly increasing, coins >= 0.
            for key in ("recognition", "writing"):
                if key not in rules or not isinstance(rules[key], list) or not rules[key]:
                    return jsonify({"error": f"缺少 {key} 规则"}), 400
                last_streak = 0
                for m in rules[key]:
                    if not isinstance(m, dict) or type(m.get("streak")) is not int or type(m.get("coins")) is not int:
                        return jsonify({"error": "规则格式错误: 需要 streak 和 coins 为整数"}), 400
                    if m["streak"] < 1 or m["coins"] < 0:
                        return jsonify({"error": "规则格式错误: 连击数需≥1，金币数需≥0"}), 400
                    if m["streak"] <= last_streak:
                        return jsonify({"error": "规则格式错误: 连击数需要从小到大排列"}), 400
                    last_streak = m["streak"]
            db.execute("INSERT INTO settings (key, value) VALUES ('coin_rules', %s) ON CONFLICT (key) DO UPDATE SET value = EXCLUDED.value",
                       (json.dumps(rules, ensure_ascii=False),))
            # Re-base every user's high-water mark on the new rules so a rule
            # change neither blocks future payouts nor pays a windfall.
            for u in db.execute(
                "SELECT id, recognition_streak, writing_streak FROM users ORDER BY id FOR UPDATE"
            ).fetchall():
                db.execute(
                    """UPDATE users SET recognition_coins_awarded = %s, writing_coins_awarded = %s
                       WHERE id = %s""",
                    (calc_streak_coins(u["recognition_streak"] or 0, False, db),
                     calc_streak_coins(u["writing_streak"] or 0, True, db), u["id"]),
                )

        if "exchange_packages" in data:
            pkgs = data["exchange_packages"]
            if not isinstance(pkgs, list):
                return jsonify({"error": "兑换套餐格式错误"}), 400
            for p in pkgs:
                if not isinstance(p.get("price"), int) or not isinstance(p.get("minutes"), int):
                    return jsonify({"error": "套餐格式错误: 需要 price 和 minutes 为整数"}), 400
            db.execute("INSERT INTO settings (key, value) VALUES ('exchange_packages', %s) ON CONFLICT (key) DO UPDATE SET value = EXCLUDED.value",
                       (json.dumps(pkgs, ensure_ascii=False),))

        db.commit()
        return jsonify({"ok": True})

    return jsonify({
        "coin_rules": _get_coin_rules(db),
        "exchange_packages": _get_exchange_packages(db),
        "exchange_rate": {"coins_per_minute": COINS_PER_GAME_MINUTE},
    })


# --- Shop & Coins routes ---

@app.route("/api/coins")
def coins_api():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    row = db.execute(
        """SELECT coins, game_minutes,
                  recognition_streak, writing_streak,
                  recognition_coins_awarded, writing_coins_awarded,
                  recognition_unanswered_exits, writing_unanswered_exits
           FROM users WHERE id = %s""",
                     (session["user_id"],)).fetchone()
    return jsonify({
        "coins": row["coins"] if row else 0,
        "game_minutes": row["game_minutes"] if row else 0,
        "recognition_streak": row["recognition_streak"] if row else 0,
        "writing_streak": row["writing_streak"] if row else 0,
        "recognition_coins_awarded": row["recognition_coins_awarded"] if row else 0,
        "writing_coins_awarded": row["writing_coins_awarded"] if row else 0,
        "recognition_unanswered_exits": row["recognition_unanswered_exits"] if row else 0,
        "writing_unanswered_exits": row["writing_unanswered_exits"] if row else 0,
        "unanswered_grace_limit": UNANSWERED_STREAK_GRACE_LIMIT,
    })


def _coin_eligibility_info(db, user_id, mode, game_grade):
    """Return coin-streak eligibility for a game grade.

    Anti-cheating: prevent farming easy books. Free practice only counts
    toward the coin streak when it is no more than three books behind the
    user's current by-lesson homework book for that question type.
    """
    if not game_grade:
        return {"eligible": False, "message": COIN_UNVERIFIED_MESSAGE}

    is_writing = mode == "dictation_handwrite"

    plans = _active_homework_plans(db, user_id)
    plan = next((p for p in plans if (p["mode"] if "mode" in p.keys() else "by_lesson") == "by_lesson"), None)
    if not plan:
        return {"eligible": False, "message": COIN_UNVERIFIED_MESSAGE}

    if is_writing:
        hw_grade = plan["writing_grade"] or plan["grade"]
    else:
        hw_grade = plan["recognition_grade"] or plan["grade"]

    if hw_grade not in GRADE_ORDER or game_grade not in GRADE_ORDER:
        return {"eligible": False, "message": COIN_UNVERIFIED_MESSAGE}

    hw_idx = GRADE_ORDER.index(hw_grade) if hw_grade in GRADE_ORDER else 0
    game_idx = GRADE_ORDER.index(game_grade) if game_grade in GRADE_ORDER else 0
    min_idx = max(0, hw_idx - COIN_STREAK_LOOKBACK_BOOKS)
    eligible = game_idx >= min_idx
    return {
        "eligible": eligible,
        "message": "" if eligible else f"{game_grade}超过范围，不参与金币连击计算（当前可计金币范围：{GRADE_ORDER[min_idx]}及以后）",
        "homework_grade": hw_grade,
        "eligible_from_grade": GRADE_ORDER[min_idx],
        "lookback_books": COIN_STREAK_LOOKBACK_BOOKS,
    }


def _check_coin_eligible(db, user_id, mode, game_grade):
    return _coin_eligibility_info(db, user_id, mode, game_grade)["eligible"]


@app.route("/api/coin-eligible")
def coin_eligible_check():
    """Check if a game mode + grade combination is eligible for coin awards."""
    if "user_id" not in session:
        return jsonify({"eligible": True})
    mode = request.args.get("mode", "")
    grade = request.args.get("grade", "")
    db = get_db()
    info = _coin_eligibility_info(db, session["user_id"], mode, grade)
    info["game_grade"] = grade
    return jsonify(info)


# ---------------------------------------------------------------------------
# Server-issued question attempts and server-side settlement of the streak.
#
# Every counted answer settles exactly one row of question_attempts, issued
# by the server together with the question. Settlement takes the user row
# lock first, then the attempt row lock, so concurrent/replayed reports can
# pay a milestone at most once and a replayed attempt changes nothing.
# ---------------------------------------------------------------------------

ATTEMPT_SOURCES = ("game", "homework", "review", "preview")
ATTEMPT_OUTCOMES = ("correct", "wrong", "unanswered", "skipped", "neutral")
CHOICE_MODES = ("char_to_pinyin", "pinyin_to_char", "listen_to_char")
STALE_CLIENT_MESSAGE = "版本已更新，请刷新页面"
ALREADY_ANSWERED_MESSAGE = "本题已作答"
DAILY_DUP_MESSAGE = "今天已答对过这个字/词，不重复计连击"
PREVIEW_STREAK_MESSAGE = "预习不计连击"
REVIEW_STREAK_MESSAGE = "复习不计连击"
READ_ALOUD_STREAK_MESSAGE = "看字读音由语音评测判定"
_STREAK_COLS = {
    "writing": ("writing_streak", "writing_coins_awarded", "writing_unanswered_exits"),
    "recognition": ("recognition_streak", "recognition_coins_awarded", "recognition_unanswered_exits"),
}


def _streak_type_for_mode(mode):
    return "writing" if mode == "dictation_handwrite" else "recognition"


def _parse_attempt_id(value):
    if isinstance(value, bool):
        return 0
    try:
        attempt_id = int(value)
    except (TypeError, ValueError):
        return 0
    return attempt_id if 0 < attempt_id < 2 ** 62 else 0


# --- Python ports of the client's answer normalisation (templates/index.html).
# Keep these in sync with normalizeHanziAnswer / hanziAnswersMatch /
# normalizePinyin / parseNumberTonePinyin / pinyinAnswersMatch.

_HANZI_CHAR_RE = re.compile(r"[㐀-鿿豈-﫿]")
# JavaScript's \s / String.prototype.trim() whitespace set.
_JS_WS = "\t\n\v\f\r    -     　﻿"
_JS_WS_SPLIT_RE = re.compile(f"[{_JS_WS}]+")
_JS_TRIM_RE = re.compile(f"^[{_JS_WS}]+|[{_JS_WS}]+$")
_TONE_VOWELS = {
    "a": "āáǎà", "e": "ēéěè", "i": "īíǐì",
    "o": "ōóǒò", "u": "ūúǔù", "ü": "ǖǘǚǜ",
}


def _js_trim(s):
    return _JS_TRIM_RE.sub("", s)


def _normalize_hanzi_answer(text):
    """normalizeHanziAnswer(): NFKC, keep only CJK ideographs."""
    return "".join(_HANZI_CHAR_RE.findall(unicodedata.normalize("NFKC", str(text or ""))))


def _hanzi_answers_match(user_text, expected_text):
    expected = _normalize_hanzi_answer(expected_text)
    return bool(expected) and _normalize_hanzi_answer(user_text) == expected


def _game_apply_tone(base, tone):
    if not base:
        return ""
    base = _js_trim(base.lower()).replace("v", "ü")
    if tone == 0:
        return base
    target = -1
    for i, ch in enumerate(base):
        if ch in ("a", "e"):
            target = i
            break
    if target == -1:
        ou_idx = base.find("ou")
        if ou_idx != -1:
            target = ou_idx
        else:
            for i in range(len(base) - 1, -1, -1):
                if base[i] in "aeiouü":
                    target = i
                    break
    if target == -1:
        return base
    ch = base[target]
    toned = _TONE_VOWELS[ch][tone - 1] if ch in _TONE_VOWELS else ch
    return base[:target] + toned + base[target + 1:]


def _parse_number_tone_pinyin(value):
    value = _js_trim(unicodedata.normalize("NFC", str(value or "")).lower()).replace("v", "ü")
    if not value:
        return ""
    last = value[-1]
    if "0" <= last <= "4":
        return _game_apply_tone(value[:-1], int(last))
    return value


def _normalize_pinyin(s):
    return " ".join(_parse_number_tone_pinyin(p) for p in _JS_WS_SPLIT_RE.split(_js_trim(str(s or "").lower())))


def _clean_pinyin_token(s):
    s = _js_trim(unicodedata.normalize("NFC", str(s or ""))).lower()
    return s.replace("’", "").replace("'", "").replace("u:", "ü").replace("v", "ü")


def _pinyin_tone_number(syllable):
    clean = _clean_pinyin_token(_parse_number_tone_pinyin(syllable))
    if re.search("[āēīōūǖ]", clean):
        return 1
    if re.search("[áéíóúǘ]", clean):
        return 2
    if re.search("[ǎěǐǒǔǚ]", clean):
        return 3
    if re.search("[àèìòùǜ]", clean):
        return 4
    return 0


def _normalized_pinyin_syllables(s):
    return [p for p in _JS_WS_SPLIT_RE.split(_normalize_pinyin(s)) if p]


def _pinyin_question_chars(expected, count):
    for key in ("question", "display_char", "character", "word"):
        chars = _HANZI_CHAR_RE.findall(str(expected.get(key) or ""))
        if len(chars) == count:
            return chars
    return []


def _equivalent_sandhi_syllables(ch, syllables, index):
    allowed = {syllables[index]}
    nxt = syllables[index + 1] if index + 1 < len(syllables) else ""
    if ch == "不" and _pinyin_tone_number(nxt) == 4:
        allowed.update(("bù", "bú"))
    if ch == "一":
        next_tone = _pinyin_tone_number(nxt)
        allowed.add("yī")
        if next_tone == 4:
            allowed.add("yí")
        elif 1 <= next_tone <= 3:
            allowed.add("yì")
    return allowed


def _pinyin_answers_match(user_answer, expected_answer, expected):
    """pinyinAnswersMatch(): strict tones, ü/v, number tones, 一/不 sandhi."""
    if _normalize_pinyin(user_answer) == _normalize_pinyin(expected_answer):
        return True
    user_syllables = _normalized_pinyin_syllables(user_answer)
    expected_syllables = _normalized_pinyin_syllables(expected_answer)
    if len(user_syllables) != len(expected_syllables):
        return False
    chars = _pinyin_question_chars(expected or {}, len(expected_syllables))
    if not chars:
        return False
    for i, expected_syllable in enumerate(expected_syllables):
        allowed = _equivalent_sandhi_syllables(chars[i], expected_syllables, i)
        if user_syllables[i] not in allowed and user_syllables[i] != expected_syllable:
            return False
    return True


def _judge_answer(expected, mode, answer):
    """Server-side verdict for an answer. Returns True/False, or None when
    the mode cannot be judged from text (read_aloud: ASR endpoint only)."""
    expected = expected or {}
    answer = "" if answer is None else str(answer)
    expected_answer = str(expected.get("answer") or "")
    if mode in CHOICE_MODES:
        exp = unicodedata.normalize("NFC", expected_answer.strip())
        return bool(exp) and unicodedata.normalize("NFC", answer.strip()) == exp
    if mode == "pinyin_typing":
        return bool(expected_answer.strip()) and _pinyin_answers_match(answer, expected_answer, expected)
    if mode == "dictation_handwrite":
        return _hanzi_answers_match(answer, expected_answer)
    return None


def _attempt_char_pinyin(q):
    mode = q.get("mode", "")
    if mode == "pinyin_to_char":
        char = q.get("display_char") or q.get("answer") or ""
        pinyin = q.get("display_pinyin") or q.get("question") or ""
    elif mode == "listen_to_char":
        char = q.get("display_char") or q.get("answer") or q.get("question") or ""
        pinyin = q.get("display_pinyin") or q.get("question_pinyin") or ""
    elif mode == "dictation_handwrite":
        char = q.get("answer") or q.get("display_char") or ""
        pinyin = q.get("question") or q.get("display_pinyin") or ""
    else:  # char_to_pinyin, pinyin_typing, read_aloud
        char = q.get("display_char") or q.get("question") or ""
        pinyin = q.get("display_pinyin") or q.get("answer") or ""
    return str(char), str(pinyin)


def _attempt_item_key(q):
    """Canonical item: 'char|pinyin' for recognition, the word for dictation."""
    char, pinyin = _attempt_char_pinyin(q)
    if q.get("mode") == "dictation_handwrite":
        return _normalize_hanzi_answer(char) or char
    return f"{char}|{pinyin}"


_EXPECTED_KEYS = (
    "answer", "question", "display_char", "display_pinyin", "options",
    "correct_index", "answer_char", "context_word", "question_pinyin",
)


def _issue_attempt(db, user_id, q, *, source, grade, assignment_id=None, question_index=None,
                   meta=None):
    """Insert a question_attempts row for question payload q, set
    q['attempt_id'] and return the id. The caller commits."""
    if source not in ATTEMPT_SOURCES:
        raise ValueError(f"bad attempt source: {source}")
    mode = q.get("mode", "")
    expected = {k: q.get(k) for k in _EXPECTED_KEYS if q.get(k) is not None}
    row = db.execute(
        """INSERT INTO question_attempts
               (user_id, source, assignment_id, question_index, grade, mode,
                streak_type, item_key, expected, meta)
           VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
           RETURNING id""",
        (
            user_id, source, assignment_id, question_index, grade or "", mode,
            _streak_type_for_mode(mode), _attempt_item_key(q), Jsonb(expected),
            Jsonb(meta or {}),
        ),
    ).fetchone()
    q["attempt_id"] = row["id"]
    return row["id"]


def _attempt_coin_eligibility(db, user_id, att):
    """Book-range rule + attempt source rules (preview/review never count;
    homework only while its assignment is pending and not stale)."""
    source = att["source"]
    if source == "preview":
        return {"eligible": False, "message": PREVIEW_STREAK_MESSAGE}
    if source == "review":
        return {"eligible": False, "message": REVIEW_STREAK_MESSAGE}
    grade = att["grade"]
    if source == "homework":
        assignment = db.execute(
            """SELECT grade, type, lesson_num, mode, status
               FROM daily_assignments WHERE id = %s AND user_id = %s""",
            (att["assignment_id"], user_id),
        ).fetchone() if att["assignment_id"] else None
        if not assignment:
            return {"eligible": False, "message": COIN_UNVERIFIED_MESSAGE}
        if assignment["status"] != "pending":
            return {"eligible": False, "message": "该作业已完成，不参与金币连击计算"}
        asn_mode = assignment["mode"] if "mode" in assignment.keys() else "by_lesson"
        if asn_mode == "book_review" and _book_review_assignment_stale_after_completion(db, user_id, assignment):
            return {"eligible": False, "message": "该册已复习完，不参与金币连击计算"}
        grade = assignment["grade"]
    return _coin_eligibility_info(db, user_id, att["mode"], grade)


def _attempt_correct_flag(status, server_correct):
    if status == "correct":
        return True
    if status in ("wrong", "unanswered", "skipped"):
        return False
    return server_correct if isinstance(server_correct, bool) else None


def _streak_payload(*, att, user, streak, awarded, coins, coins_earned, eligibility,
                    status, effect, server_correct, message, note, replayed=False,
                    original_coins_earned=None):
    expected = att["expected"] or {}
    payload = {
        "attempt_id": att["id"],
        "attempt_status": status,
        "streak_effect": effect or "none",
        "streak_type": att["streak_type"],
        "mode": att["mode"],
        "source": att["source"],
        "correct": _attempt_correct_flag(status, server_correct),
        "server_correct": server_correct,
        "expected": expected.get("answer", ""),
        "streak": streak,
        "coins_earned": coins_earned,
        "coins": coins,
        "coin_eligible": bool(eligibility.get("eligible")),
        "coin_eligibility_message": eligibility.get("message", ""),
        "game_grade": att["grade"],
        "homework_grade": eligibility.get("homework_grade", ""),
        "eligible_from_grade": eligibility.get("eligible_from_grade", ""),
        "lookback_books": eligibility.get("lookback_books", COIN_STREAK_LOOKBACK_BOOKS),
        "coins_awarded": awarded,
        "unanswered_count": 0,
        "unanswered_limit": UNANSWERED_STREAK_GRACE_LIMIT,
        "unanswered_grace": False,
        "streak_broken": effect == "reset" and not replayed,
        "counted": effect in ("+1", "reset"),
        "message": message,
        "note": note or "",
        "replayed": replayed,
        "recognition_streak": user["recognition_streak"] if att["streak_type"] != "recognition" else streak,
        "writing_streak": user["writing_streak"] if att["streak_type"] != "writing" else streak,
    }
    if original_coins_earned is not None:
        payload["original_coins_earned"] = original_coins_earned
    return payload


def _stale_streak_payload(user, mode=""):
    streak_type = _streak_type_for_mode(mode) if mode else None
    streak = user[_STREAK_COLS[streak_type][0]] if (user and streak_type) else None
    return {
        "attempt_id": None,
        "attempt_status": None,
        "streak_effect": "none",
        "correct": None,
        "streak": streak,
        "recognition_streak": user["recognition_streak"] if user else 0,
        "writing_streak": user["writing_streak"] if user else 0,
        "coins_earned": 0,
        "coins": user["coins"] if user else 0,
        "coin_eligible": False,
        "coin_eligibility_message": STALE_CLIENT_MESSAGE,
        "message": STALE_CLIENT_MESSAGE,
        "streak_broken": False,
        "counted": False,
        "stale": True,
        "unanswered_count": 0,
        "unanswered_limit": UNANSWERED_STREAK_GRACE_LIMIT,
        "unanswered_grace": False,
    }


def _settle_attempt(db, user_id, attempt_id, *, outcome, answer="", client_correct=None, note="",
                    server_correct=None):
    """Settle one issued attempt and apply its streak/coin effect.

    outcome: 'correct' | 'wrong' | 'unanswered' | 'skipped' | 'neutral'.
    Used by /api/streak, the read-aloud ASR endpoint and corrections.
    Runs in one transaction (user row FOR UPDATE, then attempt FOR UPDATE)
    and commits. Idempotent: an attempt that is no longer 'issued' is
    returned as stored and changes nothing.
    """
    if outcome not in ATTEMPT_OUTCOMES:
        raise ValueError(f"bad outcome: {outcome}")
    user = db.execute(
        """SELECT id, coins, recognition_streak, writing_streak,
                  recognition_coins_awarded, writing_coins_awarded
           FROM users WHERE id = %s FOR UPDATE""",
        (user_id,),
    ).fetchone()
    if not user:
        db.rollback()
        return {"error": "用户不存在", "_http_status": 404}
    att = db.execute(
        "SELECT * FROM question_attempts WHERE id = %s AND user_id = %s FOR UPDATE",
        (attempt_id, user_id),
    ).fetchone() if attempt_id else None
    if not att:
        db.commit()
        return _stale_streak_payload(user)

    streak_type = att["streak_type"] if att["streak_type"] in _STREAK_COLS else "recognition"
    streak_col, awarded_col, unanswered_col = _STREAK_COLS[streak_type]
    is_writing = streak_type == "writing"
    streak_before = user[streak_col] or 0
    awarded_before = user[awarded_col] or 0

    if att["status"] != "issued":
        db.commit()
        meta = att.get("meta") or {}
        return _streak_payload(
            att=att, user=user, streak=streak_before, awarded=awarded_before,
            coins=user["coins"], coins_earned=0,
            eligibility={"eligible": bool(att["coin_eligible"]), "message": ALREADY_ANSWERED_MESSAGE},
            status=att["status"], effect=att["streak_effect"], server_correct=att["server_correct"],
            message=ALREADY_ANSWERED_MESSAGE, note=att["note"], replayed=True,
            original_coins_earned=meta.get("coins_earned", 0) if isinstance(meta, dict) else 0,
        )

    eligibility = _attempt_coin_eligibility(db, user_id, att)
    coin_eligible = bool(eligibility.get("eligible"))
    if server_correct is None:
        if outcome == "correct":
            server_correct = True
        elif outcome in ("wrong", "unanswered", "skipped"):
            server_correct = False
    notes = [n for n in [note] if n]
    message = ""
    effect = "none"
    if outcome == "neutral":
        effect = "none"
    elif not coin_eligible:
        # Out-of-range practice neither increments nor resets the streak.
        effect = "none"
        message = eligibility.get("message", "")
    elif outcome == "correct":
        day_start, day_end = _local_day_bounds()
        dup = db.execute(
            """SELECT 1 FROM question_attempts
               WHERE user_id = %s AND streak_type = %s AND item_key = %s
                 AND streak_effect = '+1'
                 AND answered_at >= %s AND answered_at < %s
                 AND id <> %s
               LIMIT 1""",
            (user_id, att["streak_type"], att["item_key"], day_start, day_end, att["id"]),
        ).fetchone()
        if dup:
            effect = "none"
            message = DAILY_DUP_MESSAGE
            notes.append("daily_dup")
        else:
            effect = "+1"
    else:
        effect = "reset"

    coins_earned = 0
    new_streak = streak_before
    new_awarded = awarded_before
    coins = user["coins"]
    if effect == "+1":
        new_streak = streak_before + 1
        total_at_streak = calc_streak_coins(new_streak, is_writing, db)
        # *_coins_awarded is a high-water mark: a milestone is paid once per climb.
        coins_earned = max(0, total_at_streak - awarded_before)
        new_awarded = max(awarded_before, total_at_streak)
        row = db.execute(
            psycopg.sql.SQL(
                "UPDATE users SET {streak} = %s, {awarded} = %s, {unanswered} = 0, coins = coins + %s "
                "WHERE id = %s RETURNING coins"
            ).format(
                streak=psycopg.sql.Identifier(streak_col),
                awarded=psycopg.sql.Identifier(awarded_col),
                unanswered=psycopg.sql.Identifier(unanswered_col),
            ),
            (new_streak, new_awarded, coins_earned, user_id),
        ).fetchone()
        coins = row["coins"]
        if coins_earned > 0:
            db.execute(
                "INSERT INTO coin_transactions (user_id, amount, source, mode, grade, details) VALUES (%s, %s, %s, %s, %s, %s)",
                (user_id, coins_earned, "homework" if att["source"] == "homework" else "game",
                 att["mode"], att["grade"],
                 f"连对 {new_streak} 次 · {'写字' if is_writing else '认字'} · 题#{att['id']}"),
            )
    elif effect == "reset":
        new_streak = 0
        new_awarded = 0
        db.execute(
            psycopg.sql.SQL("UPDATE users SET {streak} = 0, {awarded} = 0, {unanswered} = 0 WHERE id = %s").format(
                streak=psycopg.sql.Identifier(streak_col),
                awarded=psycopg.sql.Identifier(awarded_col),
                unanswered=psycopg.sql.Identifier(unanswered_col),
            ),
            (user_id,),
        )

    note_text = ",".join(notes)
    db.execute(
        """UPDATE question_attempts
           SET status = %s, answered_at = now(), user_answer = %s,
               client_correct = %s, server_correct = %s, coin_eligible = %s,
               streak_effect = %s, streak_before = %s, streak_after = %s,
               awarded_before = %s, note = %s,
               meta = COALESCE(meta, '{}'::jsonb) || %s
           WHERE id = %s""",
        (
            outcome, ("" if answer is None else str(answer))[:200], client_correct, server_correct,
            coin_eligible, effect, streak_before, new_streak, awarded_before, note_text,
            Jsonb({"coins_earned": coins_earned}), att["id"],
        ),
    )
    db.commit()
    user = dict(user)
    user[streak_col] = new_streak
    return _streak_payload(
        att=att, user=user, streak=new_streak, awarded=new_awarded, coins=coins,
        coins_earned=coins_earned, eligibility=eligibility, status=outcome, effect=effect,
        server_correct=server_correct, message=message, note=note_text,
    )


JUDGE_MISMATCH_DAILY_LIMIT = 3


def _judge_mismatches_today(db, user_id):
    day_start, day_end = _local_day_bounds()
    row = db.execute(
        """SELECT COUNT(*) AS cnt FROM question_attempts
           WHERE user_id = %s AND note LIKE %s
             AND answered_at >= %s AND answered_at < %s""",
        (user_id, "%judge_mismatch%", day_start, day_end),
    ).fetchone()
    return row["cnt"] if row else 0


@app.route("/api/streak", methods=["POST"])
def streak_update():
    """Report the answer to one server-issued question attempt.

    Body: {attempt_id, correct, answer, unanswered?, skipped?}. The server
    judges the answer itself; a report without attempt_id (stale client)
    changes nothing.
    """
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    user_id = session["user_id"]
    if _rate_limited(f"streak:{user_id}", 400, 600):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    db = get_db()
    attempt_id = _parse_attempt_id(data.get("attempt_id"))
    if not attempt_id:
        user = db.execute(
            "SELECT coins, recognition_streak, writing_streak FROM users WHERE id = %s",
            (user_id,),
        ).fetchone()
        if not user:
            return jsonify({"error": "用户不存在"}), 404
        payload = _stale_streak_payload(user, str(data.get("mode") or ""))
        payload["legacy"] = True
        return jsonify(payload)

    att = db.execute(
        "SELECT id, mode, expected FROM question_attempts WHERE id = %s AND user_id = %s",
        (attempt_id, user_id),
    ).fetchone()
    client_correct = data.get("correct") is True
    answer = data.get("answer")
    answer = "" if answer is None else str(answer)[:200]
    note = ""
    server_correct = None
    if not att:
        outcome = "neutral"
    elif att["mode"] == "read_aloud":
        # Only the server ASR endpoint may judge read-aloud answers. A skip or
        # unanswered exit still breaks the streak while server ASR can grade
        # this question (otherwise the mode is practice-only).
        leaving = data.get("unanswered") is True or data.get("skipped") is True
        if leaving and _read_aloud_attempt_gradable(att["expected"]):
            outcome = "unanswered" if data.get("unanswered") is True else "skipped"
        else:
            outcome = "neutral"
            note = "read_aloud_requires_asr"
    elif data.get("unanswered") is True:
        outcome = "unanswered"
    elif data.get("skipped") is True:
        outcome = "skipped"
    else:
        verdict = _judge_answer(att["expected"], att["mode"], answer)
        server_correct = verdict
        if client_correct:
            if verdict is True:
                outcome = "correct"
            elif verdict is False and _judge_mismatches_today(db, user_id) >= JUDGE_MISMATCH_DAILY_LIMIT:
                # A real parity difference is rare; a stream of them means
                # forged "correct" reports, which then count as wrong.
                outcome = "wrong"
                note = "judge_mismatch_limit"
            else:
                # Never penalise a client/server parity difference.
                outcome = "neutral"
                note = "judge_mismatch"
        else:
            outcome = "wrong"
            if verdict is True:
                note = "client_wrong_server_right"
    result = _settle_attempt(
        db, user_id, attempt_id, outcome=outcome, answer=answer,
        client_correct=client_correct, note=note, server_correct=server_correct,
    )
    if att and att["mode"] == "read_aloud" and not result.get("replayed"):
        result["message"] = result.get("message") or READ_ALOUD_STREAK_MESSAGE
    status = result.pop("_http_status", None)
    if status:
        return jsonify(result), status
    return jsonify(result)


@app.route("/api/shop")
def shop_api():
    db = get_db()
    packages = _get_exchange_packages(db)
    rules = _get_coin_rules(db)
    payload = {
        "items": packages,
        "coin_rules": rules,
        "exchange_rate": {"coins_per_minute": COINS_PER_GAME_MINUTE},
    }
    if "user_id" in session:
        exchange_recent, game_usage_recent = _game_time_records(db, session["user_id"], limit=50)
        payload["exchange_recent"] = exchange_recent
        payload["game_usage_recent"] = game_usage_recent
    return jsonify(payload)


@app.route("/api/shop/buy", methods=["POST"])
def shop_buy():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}

    db = get_db()
    spent_coins = data.get("coins")
    if spent_coins is None and data.get("item_id") is not None:
        packages = _get_exchange_packages(db)
        package = next((p for p in packages if p["id"] == data.get("item_id")), None)
        if not package:
            return jsonify({"error": "套餐不存在"}), 404
        spent_coins = package["price"]
    try:
        spent_coins = int(spent_coins)
    except (TypeError, ValueError):
        return jsonify({"error": "请选择要兑换的金币数量"}), 400
    if spent_coins < COINS_PER_GAME_MINUTE:
        return jsonify({"error": f"至少需要 {COINS_PER_GAME_MINUTE} 个金币兑换 1 分钟"}), 400
    if spent_coins % COINS_PER_GAME_MINUTE != 0:
        return jsonify({"error": f"请选择 {COINS_PER_GAME_MINUTE} 的倍数金币"}), 400
    minutes = spent_coins // COINS_PER_GAME_MINUTE

    # Check and deduct in one statement so concurrent buys cannot overspend.
    user = db.execute(
        """UPDATE users SET coins = coins - %s
           WHERE id = %s AND coins >= %s
           RETURNING coins, game_minutes""",
        (spent_coins, session["user_id"], spent_coins),
    ).fetchone()
    if not user:
        db.rollback()
        exists = db.execute("SELECT 1 FROM users WHERE id = %s", (session["user_id"],)).fetchone()
        if not exists:
            return jsonify({"error": "用户不存在，请重新登录"}), 401
        return jsonify({"error": "金币不足"}), 400

    tx = db.execute(
        """INSERT INTO coin_transactions (user_id, amount, source, details)
           VALUES (%s, %s, 'shop', %s)
           RETURNING id, created_at""",
        (session["user_id"], -spent_coins, f"兑换 {minutes} 分钟游戏时间"),
    ).fetchone()
    tx_created_at = tx["created_at"]
    exchange_date = _today_str()
    db.execute(
        """INSERT INTO exchange_records
           (user_id, exchange_date, coins, minutes, source_transaction_id, created_at)
           VALUES (%s, %s, %s, %s, %s, %s)
           ON CONFLICT (source_transaction_id) DO NOTHING""",
        (session["user_id"], exchange_date, spent_coins, minutes, tx["id"], tx_created_at),
    )
    db.execute(
        """INSERT INTO game_usage_records
              (user_id, usage_date, minutes, purpose, source_exchange_id,
               affects_balance, created_at)
           SELECT %s, %s, %s, %s, id, 1, %s
           FROM exchange_records
           WHERE source_transaction_id = %s
           ON CONFLICT DO NOTHING""",
        (
            session["user_id"], exchange_date, minutes,
            "兑换后自动使用", tx_created_at, tx["id"],
        ),
    )
    db.commit()
    new_coins = user["coins"]
    new_minutes = user["game_minutes"]
    return jsonify({
        "ok": True,
        "coins": new_coins,
        "game_minutes": new_minutes,
        "spent_coins": spent_coins,
        "minutes": minutes,
    })


# === Homework System ===

@app.route("/homework")
def homework_page():
    # The old standalone homework page is retired: homework lives in the main
    # page (same streak/attempt rules). Keep old bookmarks working.
    return redirect(url_for("index"))


HOMEWORK_LOCK_NAMESPACE = 91


@contextmanager
def _user_homework_lock(db, user_id):
    """Serialize per-user homework changes (today's assignment creation,
    submit/plan advance, plan edits, attempt issuing) across workers.

    Session-level advisory lock (two-key form, so it can't collide with
    init_db's single-key lock). It survives the intermediate commits these
    code paths make and is released explicitly (and on disconnect).
    """
    key = int(user_id or 0)
    db.execute("SELECT pg_advisory_lock(%s, %s)", (HOMEWORK_LOCK_NAMESPACE, key))
    try:
        yield
    except BaseException:
        try:
            db.rollback()
        except Exception:
            pass
        raise
    finally:
        try:
            db.execute("SELECT pg_advisory_unlock(%s, %s)", (HOMEWORK_LOCK_NAMESPACE, key))
        except Exception:
            pass


def _get_or_create_today_assignments(db, user_id):
    """Get or auto-create today's assignments for a user."""
    today = _today_str()

    plans = _active_homework_plans(db, user_id)
    if not plans:
        existing = db.execute(
            """SELECT * FROM daily_assignments
               WHERE user_id = %s AND date = %s
               ORDER BY CASE mode
                          WHEN 'by_lesson' THEN 0
                          WHEN 'book_review' THEN 1
                          ELSE 2
                        END,
                        type, id""",
            (user_id, today),
        ).fetchall()
        return [dict(r) for r in existing]

    # Carry any still-pending assignments from earlier days onto today so
    # the student keeps their saved_progress and isn't handed a fresh
    # assignment on top of unfinished work. Once they clear the carry-overs,
    # the usual auto-advance below picks up the next lesson.
    db.execute(
        "UPDATE daily_assignments SET date = %s "
        "WHERE user_id = %s AND date < %s AND status = 'pending'",
        (today, user_id, today),
    )
    db.commit()

    existing = db.execute(
        "SELECT * FROM daily_assignments WHERE user_id = %s AND date = %s",
        (user_id, today),
    ).fetchall()

    for plan in plans:
        plan_mode = plan["mode"] if "mode" in plan.keys() else "by_lesson"
        if plan_mode == "book_review":
            plan, sync_changed = _sync_book_review_plan_completion(db, plan, commit=True)
            if sync_changed:
                existing = db.execute(
                    "SELECT * FROM daily_assignments WHERE user_id = %s AND date = %s",
                    (user_id, today),
                ).fetchall()
        plan_existing = [
            r for r in existing
            if (r["mode"] if "mode" in r.keys() else "by_lesson") == plan_mode
        ]
        has_pending = any(r["status"] == "pending" for r in plan_existing)

        if plan_mode == "book_review":
            if _book_review_plan_completed(plan):
                continue
            # Ensure the plan's current review day exists for each type. This
            # also recovers gracefully if a prior submit advanced the plan but
            # the newly-created assignment was lost before commit.
            changed = False
            for hw_type, day_col in [
                ("recognition", "recognition_lesson"),
                ("writing", "writing_lesson"),
            ]:
                type_rows = [r for r in plan_existing if r["type"] == hw_type]
                if any(r["status"] == "pending" for r in type_rows):
                    continue
                target_day = plan[day_col]
                if _book_review_type_completed(plan["grade"], hw_type, target_day):
                    continue
                has_content = _book_review_day_has_content(plan["grade"], hw_type, target_day)
                if not has_content:
                    continue
                exists = any(
                    r["status"] == "pending" and r["grade"] == plan["grade"] and r["lesson_num"] == target_day
                    for r in type_rows
                )
                if exists:
                    continue
                db.execute(
                    "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, %s, %s, %s, 'book_review')",
                    (user_id, today, hw_type, plan["grade"], target_day),
                )
                changed = True
            if changed:
                db.commit()
            continue

        if not plan_existing:
            # First visit today: create initial assignments using cross-grade search
            rec_base_grade = plan["recognition_grade"] or plan["grade"]
            wrt_base_grade = plan["writing_grade"] or plan["grade"]
            rec_grade, rec_ln = find_next_lesson_across_grades(
                rec_base_grade, plan["recognition_lesson"], "识字")
            wrt_grade, wrt_ln = find_next_lesson_across_grades(
                wrt_base_grade, plan["writing_lesson"], "词语")
            if rec_grade and rec_ln:
                db.execute(
                    "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, 'recognition', %s, %s, 'by_lesson')",
                    (user_id, today, rec_grade, rec_ln),
                )
            if wrt_grade and wrt_ln:
                db.execute(
                    "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, 'writing', %s, %s, 'by_lesson')",
                    (user_id, today, wrt_grade, wrt_ln),
                )
            db.commit()
        elif not has_pending:
            # No pending work today — either (a) everything's done and we should
            # advance to the next lesson, or (b) one type was carried over and
            # completed but the other type has nothing for today yet. Both cases
            # call for creating a fresh assignment from the plan's current
            # lesson pointer for any type that either has no rows today at all
            # or only has completed rows.
            changed = False
            for hw_type, content_key in [("recognition", "识字"), ("writing", "词语")]:
                type_assignments = [dict(r) for r in plan_existing if r["type"] == hw_type]
                if any(a["status"] == "pending" for a in type_assignments):
                    continue  # should not happen — has_pending was False above
                plan_lesson = plan["recognition_lesson"] if hw_type == "recognition" else plan["writing_lesson"]
                base_grade = (plan["recognition_grade"] if hw_type == "recognition" else plan["writing_grade"]) or plan["grade"]
                next_grade, next_ln = find_next_lesson_across_grades(
                    base_grade, plan_lesson, content_key)
                if not next_grade:
                    continue
                dup = any(a["grade"] == next_grade and a["lesson_num"] == next_ln for a in type_assignments)
                if dup:
                    continue
                db.execute(
                    "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, %s, %s, %s, 'by_lesson')",
                    (user_id, today, hw_type, next_grade, next_ln),
                )
                changed = True
            if changed:
                db.commit()

    rows = db.execute(
        """SELECT * FROM daily_assignments
           WHERE user_id = %s AND date = %s
           ORDER BY CASE mode
                      WHEN 'by_lesson' THEN 0
                      WHEN 'book_review' THEN 1
                      ELSE 2
                    END,
                    type, id""",
        (user_id, today),
    ).fetchall()
    return [dict(r) for r in rows]


@app.route("/api/homework/today")
def homework_today():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    with _user_homework_lock(db, session["user_id"]):
        assignments = _get_or_create_today_assignments(db, session["user_id"])
    plan_infos = [_homework_plan_info(p) for p in _active_homework_plans(db, session["user_id"])]
    plan_info = plan_infos[0] if plan_infos else None
    # Check if there are wrong answers from previous days needing review
    today = _today_str()
    review_items = db.execute(
        f"""SELECT DISTINCT ON (character, mode) character, pinyin, words, grade, mode, review_count
           FROM wrong_answers
           WHERE user_id = %s AND {_local_date_sql('created_at')} < %s
           ORDER BY character, mode, review_count ASC, created_at DESC""",
        (session["user_id"], today),
    ).fetchall()
    review_needed = [dict(r) for r in review_items]
    for item in review_needed:
        if item.get("mode") != "dictation_handwrite":
            item_words = _recognition_word_hint(
                item.get("character", ""), item.get("pinyin", ""),
                item.get("grade", ""), item.get("words", ""),
            )
            item["words"] = item_words
            _add_recognition_context(
                item, item.get("character", ""), item.get("pinyin", ""),
                item.get("grade", ""), 0, item_words,
            )
        else:
            _add_dictation_homophone_hint(
                item, item.get("character", ""), item.get("pinyin", ""),
            )
    writing_chars = {r["character"] for r in review_needed if r["mode"] == "dictation_handwrite"}
    review_needed = [r for r in review_needed
                     if r["mode"] == "dictation_handwrite" or r["character"] not in writing_chars]

    return jsonify({
        "assignments": assignments,
        "plan": plan_info,
        "plans": plan_infos,
        "review_needed": review_needed,
    })


@app.route("/api/homework/book_review/restart", methods=["POST"])
def homework_book_review_restart():
    """Restart the active book-review plan from day 1 after one full pass."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    db = get_db()
    with _user_homework_lock(db, session["user_id"]):
        return _homework_book_review_restart_locked(db)


def _homework_book_review_restart_locked(db):
    plan = db.execute(
        """SELECT * FROM homework_plans
           WHERE user_id = %s AND active = 1 AND mode = 'book_review'
           ORDER BY id DESC LIMIT 1""",
        (session["user_id"],),
    ).fetchone()
    if not plan:
        return jsonify({"error": "没有正在使用的分册复习计划"}), 404

    plan, _ = _sync_book_review_plan_completion(db, plan, commit=False)
    if not _book_review_plan_completed(plan):
        return jsonify({"error": "该册还没有复习完，完成后才能重新开始"}), 400

    today = _today_str()
    db.execute(
        """DELETE FROM daily_assignments
           WHERE user_id = %s AND date = %s AND mode = 'book_review'
             AND status = 'pending'""",
        (session["user_id"], today),
    )
    db.execute(
        """UPDATE homework_plans
           SET recognition_lesson = 1, writing_lesson = 1
           WHERE id = %s""",
        (plan["id"],),
    )
    created = []
    for hw_type in ("recognition", "writing"):
        if not _book_review_day_has_content(plan["grade"], hw_type, 1):
            continue
        row = db.execute(
            """INSERT INTO daily_assignments
               (user_id, date, type, grade, lesson_num, mode)
               VALUES (%s, %s, %s, %s, 1, 'book_review')
               RETURNING id, type, grade, lesson_num, mode, status""",
            (session["user_id"], today, hw_type, plan["grade"]),
        ).fetchone()
        created.append(dict(row))
    db.commit()
    return jsonify({"ok": True, "assignments": created})


@app.route("/api/homework/review_submit", methods=["POST"])
def homework_review_submit():
    """Mark review items as reviewed after completing review quiz."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    items = data.get("items", [])
    if not isinstance(items, list):
        items = []
    db = get_db()
    delete_all = data.get("delete_all", False)
    today = _today_str()
    for item in items:
        if not isinstance(item, dict):
            continue
        character = item.get("character", "")
        mode = item.get("mode", "")
        if delete_all:
            # Voluntary review: delete all matching wrong answers
            db.execute(
                "DELETE FROM wrong_answers WHERE user_id = %s AND character = %s AND mode = %s",
                (session["user_id"], character, mode),
            )
        else:
            # Pre-homework review: only delete old wrong answers (before today)
            db.execute(
                f"DELETE FROM wrong_answers WHERE user_id = %s AND character = %s AND mode = %s AND {_local_date_sql('created_at')} < %s",
                (session["user_id"], character, mode, today),
            )
    db.commit()
    return jsonify({"ok": True})


@app.route("/api/homework/start/<int:assignment_id>")
def homework_start(assignment_id):
    """Generate all questions for a homework assignment."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    stale = _stale_client_response()
    if stale:
        return stale
    if not (0 < assignment_id < 2 ** 31):
        return jsonify({"error": "作业不存在"}), 404
    db = get_db()
    assignment = db.execute(
        "SELECT * FROM daily_assignments WHERE id = %s AND user_id = %s",
        (assignment_id, session["user_id"]),
    ).fetchone()
    if not assignment:
        return jsonify({"error": "作业不存在"}), 404

    grade = assignment["grade"]
    lesson_num = assignment["lesson_num"]
    hw_type = assignment["type"]
    asn_mode = assignment["mode"] if "mode" in assignment.keys() else "by_lesson"

    if assignment["status"] == "completed":
        return jsonify({"error": "这份作业已经完成"}), 400
    if asn_mode == "book_review" and _book_review_assignment_stale_after_completion(
        db, session["user_id"], assignment
    ):
        db.execute(
            "DELETE FROM daily_assignments WHERE id = %s AND status = 'pending'",
            (assignment_id,),
        )
        db.commit()
        return jsonify({"error": "该册已复习完，请重新开始复习后再做题"}), 400

    # Collect raw entries for this assignment (both modes produce the same
    # {word, pinyin} shape, question-building then diverges by hw_type)
    if asn_mode == "book_review":
        split = get_book_review_split(grade)
        day = lesson_num
        if not (1 <= day <= BOOK_REVIEW_DAYS):
            return jsonify({"error": f"无效的复习天数: {day}"}), 400
        if hw_type == "recognition":
            entries = split["recognition"][day - 1]
        elif hw_type == "writing":
            entries = split["writing"][day - 1]
        else:
            entries = []
        if not entries:
            return jsonify({"error": "该天暂无数据"}), 400
    else:
        lessons = HOMEWORK_LESSONS.get(grade, {})
        lesson_data = lessons.get(lesson_num, {})
        if hw_type == "recognition":
            entries = lesson_data.get("认字", []) or lesson_data.get("识字", [])
            if not entries:
                return jsonify({"error": "该课暂无识字数据"}), 400
        elif hw_type == "writing":
            entries = [e for e in lesson_data.get("词语", []) if len(e.get("word", "")) >= 2]
            if not entries:
                return jsonify({"error": "该课暂无词语数据"}), 400
        else:
            entries = []

    questions = []
    if hw_type == "recognition":
        all_chars = CHARACTERS.get(grade, [])
        for entry in entries:
            word_hint_list = []
            for c in all_chars:
                if c["char"] == entry["word"]:
                    word_hint_list = c.get("words", [])
                    break
            # For single multi-pronunciation characters, add context word
            context_word = ""
            char_text = entry["word"]
            is_polyphonic = False
            if len(char_text) == 1 and char_text in MULTI_PINYIN:
                is_polyphonic = True
                # context lookup uses lesson_num only in by_lesson mode; in
                # book_review the lesson_num is a day index and the lookup
                # would come up empty — passing it is harmless.
                context_word = _find_context_word(
                    char_text, entry["pinyin"], grade, lesson_num)
            # Recognition homework uses pinyin typing mode (给汉字注音)
            q = {
                "mode": "pinyin_typing",
                "question": entry["word"],
                "answer": entry["pinyin"],
                "word_hint": _recognition_word_hint(entry["word"], entry["pinyin"], grade, "、".join(word_hint_list)),
                "display_char": entry["word"],
                "display_pinyin": entry["pinyin"],
            }
            if is_polyphonic:
                q["is_polyphonic"] = True
            if context_word:
                q["context_word"] = context_word
            questions.append(q)
        random.shuffle(questions)
    elif hw_type == "writing":
        for entry in entries:
            if len(entry["word"]) < 2:
                continue
            q = {
                "mode": "dictation_handwrite",
                "question": entry["pinyin"],
                "answer": entry["word"],
                "display_char": entry["word"], "display_pinyin": entry["pinyin"],
            }
            if _pinyin_has_other_word(entry["pinyin"], entry["word"]):
                hint = HOMOPHONE_HINTS.get(entry["word"])
                if hint:
                    q["homophone_hint"] = hint
            questions.append(q)
        random.shuffle(questions)

    # One server-issued attempt per question. A restart of the same
    # assignment reuses the attempts already issued for the same
    # (mode, item) -- answered ones stay answered, so replays are neutral.
    with _user_homework_lock(db, session["user_id"]):
        existing_attempts = db.execute(
            """SELECT id, mode, item_key, status FROM question_attempts
               WHERE user_id = %s AND assignment_id = %s AND source = 'homework'
               ORDER BY id""",
            (session["user_id"], assignment_id),
        ).fetchall()
        reusable = {}
        for row in existing_attempts:
            reusable.setdefault((row["mode"], row["item_key"]), []).append(row)
        for idx, q in enumerate(questions):
            pool = reusable.get((q["mode"], _attempt_item_key(q)))
            if pool:
                row = pool.pop(0)
                q["attempt_id"] = row["id"]
                q["attempt_status"] = row["status"]
            else:
                _issue_attempt(db, session["user_id"], q, source="homework", grade=grade,
                               assignment_id=assignment_id, question_index=idx)
                q["attempt_status"] = "issued"
        try:
            has_saved = bool(json.loads(assignment.get("saved_progress") or "null"))
        except (json.JSONDecodeError, TypeError):
            has_saved = False
        if not has_saved:
            # Fresh start: open attempts for items that are no longer part of
            # this lesson (content changed) can never be answered; close them
            # without any streak effect so they cannot block the submit.
            orphan_ids = [row["id"] for rows in reusable.values() for row in rows if row["status"] == "issued"]
            if orphan_ids:
                db.execute(
                    """UPDATE question_attempts
                       SET status = 'neutral', answered_at = now(), streak_effect = 'none',
                           coin_eligible = FALSE, note = 'orphaned'
                       WHERE user_id = %s AND id = ANY(%s) AND status = 'issued'""",
                    (session["user_id"], orphan_ids),
                )
        db.commit()

    # Check for saved progress
    saved = assignment.get("saved_progress", "") or ""
    saved_data = None
    if saved:
        try:
            saved_data = json.loads(saved)
        except (json.JSONDecodeError, TypeError):
            saved_data = None

    resp = {
        "assignment_id": assignment_id,
        "type": hw_type,
        "grade": grade,
        "lesson_num": lesson_num,
        "questions": questions,
        "total": len(questions),
    }
    if saved_data:
        _attach_attempts_to_saved_questions(db, session["user_id"], assignment_id, questions, saved_data)
        resp["saved_progress"] = saved_data
    return jsonify(resp)


def _attach_attempts_to_saved_questions(db, user_id, assignment_id, questions, saved_data):
    """Saved progress stores the client's question list. Make every saved
    question carry this assignment's attempt for the same item (progress
    saved before attempts existed, or with foreign ids, gets fixed here)."""
    saved_questions = saved_data.get("questions") if isinstance(saved_data, dict) else None
    if not isinstance(saved_questions, list):
        return
    by_key = {}
    for q in questions:
        by_key.setdefault((q.get("mode"), _attempt_item_key(q)), []).append(q.get("attempt_id"))
    rows = db.execute(
        "SELECT id, status FROM question_attempts WHERE user_id = %s AND assignment_id = %s AND source = 'homework'",
        (user_id, assignment_id),
    ).fetchall()
    status_by_id = {r["id"]: r["status"] for r in rows}
    used = {_parse_attempt_id(sq.get("attempt_id")) for sq in saved_questions if isinstance(sq, dict)}
    for sq in saved_questions:
        if not isinstance(sq, dict):
            continue
        current = _parse_attempt_id(sq.get("attempt_id"))
        if current not in status_by_id:
            # Same item listed twice gets distinct attempts in order; extra
            # copies (client retries) share the first one.
            ids = by_key.get((sq.get("mode"), _attempt_item_key(sq))) or []
            free = [i for i in ids if i not in used]
            current = free[0] if free else (ids[0] if ids else None)
            used.add(current)
        if current:
            sq["attempt_id"] = current
            sq["attempt_status"] = status_by_id.get(current, "issued")
        else:
            sq.pop("attempt_id", None)


@app.route("/api/homework/preview/<int:assignment_id>")
def homework_preview(assignment_id):
    """Generate preview (预习) questions for a homework assignment.
    Supports modes: char_to_pinyin, pinyin_to_char, listen_to_char."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    if _rate_limited(_rate_key("homework_preview"), 120, 600):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    db = get_db()
    assignment = db.execute(
        "SELECT * FROM daily_assignments WHERE id = %s AND user_id = %s",
        (assignment_id, session["user_id"]),
    ).fetchone()
    if not assignment:
        return jsonify({"error": "作业不存在"}), 404

    grade = assignment["grade"]
    lesson_num = assignment["lesson_num"]
    asn_mode = assignment["mode"] if "mode" in assignment.keys() else "by_lesson"
    hw_type = assignment["type"]
    mode = request.args.get("mode", "char_to_pinyin")
    if mode not in ("char_to_pinyin", "pinyin_to_char", "listen_to_char"):
        mode = "char_to_pinyin"

    # 分册复习: preview must use the exact same pool as the day's homework.
    # lesson_num here is a day index (1..7) into the book-review split, not
    # a lesson number, so looking it up in HOMEWORK_LESSONS would return
    # the wrong content (or nothing).
    if asn_mode == "book_review":
        split = get_book_review_split(grade)
        day = lesson_num
        if not (1 <= day <= BOOK_REVIEW_DAYS):
            return jsonify({"error": f"无效的复习天数: {day}"}), 400
        entries = split.get(hw_type, [[]])[day - 1] if hw_type in ("recognition", "writing") else []
    else:
        lessons = HOMEWORK_LESSONS.get(grade, {})
        lesson_data = lessons.get(lesson_num, {})
        entries = lesson_data.get("认字", []) or lesson_data.get("识字", [])

    if not entries:
        return jsonify({"error": "该课暂无数据"}), 400

    all_chars = CHARACTERS.get(grade, [])
    grade_words = WORDS.get(grade, [])
    # Pre-build a length -> candidate word list so multi-char entries get
    # matching-字数 distractors without O(n) rescans per question.
    words_by_len: dict[int, list[dict]] = {}
    for w in grade_words:
        words_by_len.setdefault(len(w["word"]), []).append(
            {"char": w["word"], "pinyin": w["pinyin"], "words": []}
        )

    questions = []
    for entry in entries:
        word_text = entry["word"]
        correct = {"char": word_text, "pinyin": entry["pinyin"], "words": []}
        if len(word_text) == 1:
            # Single char: use CHARACTERS pool for hints + distractors
            correct["words"] = _char_word_examples(word_text, entry["pinyin"], grade)
            others = [c for c in all_chars if c["char"] != word_text]
        else:
            # Multi-char 词语: pool = same-length 词语 from this grade, falling
            # back to all grades if fewer than 4 candidates exist.
            others = [c for c in words_by_len.get(len(word_text), []) if c["char"] != word_text]
            if len(others) < 4:
                for g, ws in WORDS.items():
                    if g == grade:
                        continue
                    for w in ws:
                        if len(w["word"]) == len(word_text) and w["word"] != word_text:
                            others.append({"char": w["word"], "pinyin": w["pinyin"], "words": []})

        if mode == "char_to_pinyin":
            distractors = _pick_distractors(correct, others, key="pinyin")
            options = [correct["pinyin"]] + [d["pinyin"] for d in distractors]
            random.shuffle(options)
            q = {
                "mode": mode, "question": correct["char"],
                "options": options, "correct_index": options.index(correct["pinyin"]),
                "answer": correct["pinyin"],
                "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
                "display_char": correct["char"], "display_pinyin": correct["pinyin"],
            }
            if correct["char"] in MULTI_PINYIN:
                q["is_polyphonic"] = True
                cw = _find_context_word(correct["char"], correct["pinyin"], grade, lesson_num)
                if not cw and correct.get("words"):
                    cw = correct["words"][0]
                if cw:
                    q["context_word"] = cw
            questions.append(q)
        elif mode == "pinyin_to_char":
            distractors = _pick_distractors(correct, others, key="char")
            options = [correct["char"]] + [d["char"] for d in distractors]
            random.shuffle(options)
            questions.append({
                "mode": mode, "question": correct["pinyin"],
                "options": options, "correct_index": options.index(correct["char"]),
                "answer": correct["char"],
                "word_hint": _recognition_word_hint(correct["char"], correct["pinyin"], grade, "、".join(correct["words"])),
                "display_char": correct["char"], "display_pinyin": correct["pinyin"],
            })
        elif mode == "listen_to_char":
            # Skip a 多音字 the TTS could read with another pronunciation
            # when no context word with the asked reading is available.
            tts_text = _listen_tts_text(correct["char"], correct["pinyin"], grade, lesson_num)
            if not tts_text:
                continue
            q = _listen_question_payload(correct, others, grade, tts_text)
            q["display_char"] = correct["char"]
            q["display_pinyin"] = correct["pinyin"]
            questions.append(q)

    if not questions:
        return jsonify({"error": "该课暂无可预习的题目"}), 400
    random.shuffle(questions)
    # Preview attempts are issued so every report carries an attempt_id;
    # settlement always treats source='preview' as neutral (预习不计连击).
    for idx, q in enumerate(questions):
        _issue_attempt(db, session["user_id"], q, source="preview", grade=grade,
                       assignment_id=assignment_id, question_index=idx)
    db.commit()
    return jsonify({
        "assignment_id": assignment_id,
        "grade": grade,
        "lesson_num": lesson_num,
        "questions": questions,
        "total": len(questions),
        "streak_counted": False,
        "streak_message": PREVIEW_STREAK_MESSAGE,
    })


def _int_or(value, default=0):
    if isinstance(value, bool):
        return default
    try:
        return int(value)
    except (TypeError, ValueError):
        return default


def _grade_lesson_pos(grade, lesson):
    if grade not in GRADE_ORDER:
        return None
    return (GRADE_ORDER.index(grade), _int_or(lesson, 0))


@app.route("/api/homework/submit", methods=["POST"])
def homework_submit():
    """Submit completed homework assignment results.

    The assignment is claimed atomically (pending -> completed); only the
    request that wins the claim advances the plan and records wrong items.
    Repeated/concurrent submits return already_completed and change nothing.
    """
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401

    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    assignment_id = _int_or(data.get("assignment_id"), 0)
    if not (0 < assignment_id < 2 ** 31):
        return jsonify({"error": "参数错误"}), 400
    total_questions = max(0, min(_int_or(data.get("total_questions"), 0), 500))
    correct_answers = max(0, min(_int_or(data.get("correct_answers"), 0), total_questions))
    time_spent = max(0, min(_int_or(data.get("time_spent", 0) or 0, 0), 12 * 60 * 60))
    wrong_item_list = data.get("wrong_items", [])
    if not isinstance(wrong_item_list, list):
        wrong_item_list = []
    wrong_item_list = [item for item in wrong_item_list if isinstance(item, dict)][:500]

    db = get_db()
    with _user_homework_lock(db, session["user_id"]):
        body, status = _homework_submit_locked(
            db, session["user_id"], assignment_id, total_questions,
            correct_answers, time_spent, wrong_item_list,
        )
    return jsonify(body), status


def _homework_attempt_correct(att):
    """A homework attempt counts as correct when the server settled it
    correct, or neutral on a client-correct answer the server could not
    judge. A judge mismatch is not correct (server verdict wins)."""
    if att["status"] == "correct":
        return True
    return (att["status"] == "neutral" and att["client_correct"] is True
            and "judge_mismatch" not in (att["note"] or ""))


def _client_wrong_item_key(item):
    mode = _string_value(item.get("mode", ""))
    char = _string_value(item.get("character", ""))
    if mode == "dictation_handwrite":
        return mode, _normalize_hanzi_answer(char) or char
    return mode, f"{char}|{_string_value(item.get('pinyin', ''))}"


def _homework_wrong_items(wrong_attempts, client_items):
    """Wrong-item records for the attempts that were not answered correctly.
    Client items are used only to add display details to a matching attempt."""
    by_key = {}
    for item in client_items:
        by_key.setdefault(_client_wrong_item_key(item), []).append(item)
    out = []
    for att in wrong_attempts:
        expected = att["expected"] or {}
        mode = att["mode"] or ""
        char, pinyin = _attempt_char_pinyin(dict(expected, mode=mode))
        matches = by_key.get((mode, att["item_key"])) or []
        client = matches.pop(0) if matches else {}
        question = _string_value(client.get("question", ""))
        if not question:
            question = _string_value(expected.get("question", ""))
            if expected.get("context_word"):
                question = f"{question}（{_string_value(expected.get('context_word'))}）"
        out.append({
            "character": char,
            "pinyin": pinyin,
            "words": _string_value(client.get("words", "")) or (char if mode == "dictation_handwrite" else ""),
            "mode": mode,
            "question": question,
            "correct_answer": _string_value(expected.get("answer", "")),
            "user_answer": (att["user_answer"] or "") if att["status"] != "skipped" else (att["user_answer"] or "跳过"),
        })
    return out


def _homework_submit_locked(db, user_id, assignment_id, total_questions, correct_answers,
                            time_spent, wrong_item_list):
    assignment = db.execute(
        "SELECT * FROM daily_assignments WHERE id = %s AND user_id = %s",
        (assignment_id, user_id),
    ).fetchone()
    if not assignment:
        return {"error": "作业不存在"}, 404

    def _pending_count():
        row = db.execute(
            "SELECT COUNT(*) as cnt FROM daily_assignments WHERE user_id = %s AND date = %s AND status != 'completed'",
            (user_id, _today_str()),
        ).fetchone()
        return row["cnt"]

    if assignment["status"] != "pending":
        db.commit()
        return {
            "ok": True,
            "already_completed": True,
            "coins_earned": 0,
            "all_done": _pending_count() == 0,
            "next_assignment": None,
            "book_review_completed": False,
        }, 200

    # The result comes from the server-issued attempts, not from the client:
    # every question must have been answered (an in-app exit counts as
    # answered), the score is the count of correct attempts and the wrong
    # list covers exactly the attempts that were not answered correctly.
    attempts = db.execute(
        """SELECT id, mode, item_key, status, expected, user_answer, client_correct, note
           FROM question_attempts
           WHERE user_id = %s AND assignment_id = %s AND source = 'homework'
             AND COALESCE(note, '') <> 'orphaned'
           ORDER BY id""",
        (user_id, assignment_id),
    ).fetchall()
    if not attempts:
        db.rollback()
        return {"error": "还没有作答，不能提交"}, 400
    open_count = sum(1 for a in attempts if a["status"] == "issued")
    if open_count:
        db.rollback()
        return {"error": "还有题目没有作答，不能提交", "unanswered_count": open_count}, 400
    total_questions = len(attempts)
    wrong_attempts = [a for a in attempts if not _homework_attempt_correct(a)]
    correct_answers = total_questions - len(wrong_attempts)
    wrong_item_list = _homework_wrong_items(wrong_attempts, wrong_item_list)
    wrong_items = json.dumps(wrong_item_list, ensure_ascii=False)

    claimed = db.execute(
        """UPDATE daily_assignments
           SET status = 'completed', total_questions = %s, correct_answers = %s,
               time_spent = %s, wrong_items = %s, saved_progress = '',
               completed_at = CURRENT_TIMESTAMP
           WHERE id = %s AND user_id = %s AND status = 'pending'
           RETURNING id""",
        (total_questions, correct_answers, time_spent, wrong_items, assignment_id, user_id),
    ).fetchone()
    if not claimed:
        db.rollback()
        return {
            "ok": True,
            "already_completed": True,
            "coins_earned": 0,
            "all_done": _pending_count() == 0,
            "next_assignment": None,
            "book_review_completed": False,
        }, 200

    asn_mode = assignment["mode"] if "mode" in assignment.keys() else "by_lesson"
    # Advance the plan pointer only for the request that claimed the
    # assignment, and never move it backwards (a leftover assignment from an
    # older plan must not skip the new plan's lesson).
    plan = db.execute(
        "SELECT * FROM homework_plans WHERE user_id = %s AND active = 1 AND mode = %s ORDER BY id DESC LIMIT 1",
        (user_id, asn_mode),
    ).fetchone()
    first_completion = bool(plan)
    book_review_completed = False
    if first_completion:
        if asn_mode == "book_review":
            next_day = find_next_book_review_day(
                assignment["grade"], assignment["lesson_num"], assignment["type"]
            )
            target_day = next_day or BOOK_REVIEW_COMPLETE_DAY
            day_col = "recognition_lesson" if assignment["type"] == "recognition" else "writing_lesson"
            if target_day > _int_or(plan[day_col], 1):
                if assignment["type"] == "recognition":
                    db.execute("UPDATE homework_plans SET recognition_lesson = %s WHERE id = %s",
                               (target_day, plan["id"]))
                else:
                    db.execute("UPDATE homework_plans SET writing_lesson = %s WHERE id = %s",
                               (target_day, plan["id"]))
            synced_plan = db.execute(
                "SELECT * FROM homework_plans WHERE id = %s", (plan["id"],)
            ).fetchone()
            synced_plan, _ = _sync_book_review_plan_completion(db, synced_plan, commit=False)
            book_review_completed = _book_review_plan_completed(synced_plan)
        else:
            content_key = "识字" if assignment["type"] == "recognition" else "词语"
            if assignment["type"] == "recognition":
                base_grade = plan["recognition_grade"] or plan["grade"]
                current_lesson = plan["recognition_lesson"]
            else:
                base_grade = plan["writing_grade"] or plan["grade"]
                current_lesson = plan["writing_lesson"]

            next_grade, next_ln = find_next_lesson_across_grades(
                assignment["grade"], _int_or(assignment["lesson_num"], 0) + 1, content_key)
            pos_next = _grade_lesson_pos(next_grade, next_ln) if next_grade else None
            pos_cur = _grade_lesson_pos(base_grade, current_lesson)
            if pos_next is None or pos_cur is None:
                # Unknown book order: keep the previous behaviour.
                next_grade, next_ln = find_next_lesson_across_grades(base_grade, current_lesson + 1, content_key)
                advance = bool(next_grade and next_ln)
            else:
                advance = pos_next > pos_cur
            if advance:
                if assignment["type"] == "recognition":
                    db.execute("UPDATE homework_plans SET recognition_lesson = %s, recognition_grade = %s WHERE id = %s",
                               (next_ln, next_grade, plan["id"]))
                else:
                    db.execute("UPDATE homework_plans SET writing_lesson = %s, writing_grade = %s WHERE id = %s",
                               (next_ln, next_grade, plan["id"]))

    # Also record wrong answers in the main wrong_answers table
    source_label = _source_label(
        "homework",
        grade=assignment["grade"],
        assignment_type=assignment["type"],
        lesson_num=assignment["lesson_num"],
        assignment_mode=asn_mode,
    )
    for idx, item in enumerate(wrong_item_list):
        item_mode = _string_value(item.get("mode", ""))
        item_words = _string_value(item.get("words", ""))
        if item_mode != "dictation_handwrite":
            item_words = _recognition_word_hint(
                _string_value(item.get("character", "")), _string_value(item.get("pinyin", "")),
                assignment["grade"], item_words,
            )
        db.execute(
            "INSERT INTO wrong_answers (user_id, character, pinyin, words, grade, mode) VALUES (%s, %s, %s, %s, %s, %s)",
            (user_id, _string_value(item.get("character", "")), _string_value(item.get("pinyin", "")),
             item_words, assignment["grade"], item_mode),
        )
        payload = _wrong_item_payload(item, fallback_grade=assignment["grade"])
        event_key = f"homework:{assignment_id}:{idx}:{payload['character']}:{payload['mode']}"
        _insert_wrong_event(
            db,
            user_id,
            item,
            source="homework",
            source_id=assignment_id,
            source_date=assignment["date"],
            source_label=source_label,
            event_key=event_key,
            fallback_grade=assignment["grade"],
        )

    # Coins are now awarded in real-time via /api/streak during the quiz
    coins_earned = 0

    # Auto-create the next assignment if this was first completion.
    next_assignment = None
    if first_completion:
        today = _today_str()
        # Re-read the updated plan to get the advanced grade/lesson
        updated_plan = db.execute(
            "SELECT * FROM homework_plans WHERE id = %s", (plan["id"],)
        ).fetchone()
        if asn_mode == "book_review":
            updated_plan, _ = _sync_book_review_plan_completion(db, updated_plan, commit=False)
            next_grade = updated_plan["grade"]
            next_lesson = updated_plan["recognition_lesson"] if assignment["type"] == "recognition" else updated_plan["writing_lesson"]
            has_content = (
                not _book_review_type_completed(next_grade, assignment["type"], next_lesson)
                and _book_review_day_has_content(next_grade, assignment["type"], next_lesson)
            )
        else:
            if assignment["type"] == "recognition":
                next_grade = updated_plan["recognition_grade"] or updated_plan["grade"]
                next_lesson = updated_plan["recognition_lesson"]
            else:
                next_grade = updated_plan["writing_grade"] or updated_plan["grade"]
                next_lesson = updated_plan["writing_lesson"]

            # Check the next lesson actually has content
            next_lessons = HOMEWORK_LESSONS.get(next_grade, {})
            content_key = "识字" if assignment["type"] == "recognition" else "词语"
            has_content = bool(next_lessons.get(next_lesson, {}).get(content_key))

        if has_content and not (next_grade == assignment["grade"] and next_lesson == assignment["lesson_num"]):
            # Check no duplicate pending/completed row for same type+grade+lesson today
            dup = db.execute(
                "SELECT id FROM daily_assignments WHERE user_id = %s AND date = %s AND type = %s AND grade = %s AND lesson_num = %s AND mode = %s",
                (user_id, today, assignment["type"], next_grade, next_lesson, asn_mode),
            ).fetchone()
            pending_same_type = db.execute(
                "SELECT id FROM daily_assignments WHERE user_id = %s AND type = %s AND mode = %s AND status = 'pending' LIMIT 1",
                (user_id, assignment["type"], asn_mode),
            ).fetchone()
            if not dup and not pending_same_type:
                cur = db.execute(
                    "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, %s, %s, %s, %s) RETURNING id",
                    (user_id, today, assignment["type"], next_grade, next_lesson, asn_mode),
                )
                next_assignment = {
                    "id": cur.fetchone()["id"],
                    "type": assignment["type"],
                    "grade": next_grade,
                    "lesson_num": next_lesson,
                    "mode": asn_mode,
                }

    db.commit()

    return {
        "ok": True,
        "coins_earned": coins_earned,
        "all_done": _pending_count() == 0,
        "next_assignment": next_assignment,
        "book_review_completed": book_review_completed,
        "total_questions": total_questions,
        "correct_answers": correct_answers,
        "wrong_items": wrong_item_list,
    }, 200


@app.route("/api/homework/save_progress", methods=["POST"])
def homework_save_progress():
    """Save partial homework progress so user can resume later."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        data = {}
    assignment_id = _int_or(data.get("assignment_id"), 0)
    progress = data.get("progress")  # JSON string with currentIndex, correctCount, wrongItems, questions, timeElapsed
    if not (0 < assignment_id < 2 ** 31) or progress is None:
        return jsonify({"error": "参数错误"}), 400
    db = get_db()
    assignment = db.execute(
        "SELECT * FROM daily_assignments WHERE id = %s AND user_id = %s",
        (assignment_id, session["user_id"]),
    ).fetchone()
    if not assignment:
        return jsonify({"error": "作业不存在"}), 404
    # A late (keepalive) save must not re-attach progress to a submitted assignment.
    db.execute(
        "UPDATE daily_assignments SET saved_progress = %s WHERE id = %s AND status = 'pending'",
        (json.dumps(progress, ensure_ascii=False), assignment_id),
    )
    db.commit()
    return jsonify({"ok": True})


@app.route("/api/homework/progress")
def homework_progress():
    """Get homework progress for all grades."""
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401

    db = get_db()
    plans = db.execute(
        "SELECT * FROM homework_plans WHERE user_id = %s ORDER BY id",
        (session["user_id"],),
    ).fetchall()

    progress = []
    for p in plans:
        rec_grade = p["recognition_grade"] or p["grade"]
        wrt_grade = p["writing_grade"] or p["grade"]
        p_mode = p["mode"] if "mode" in p.keys() else "by_lesson"
        # Per UX: only show by_lesson plans on the progress dashboard.
        # Book-review progress is tracked elsewhere.
        if p_mode != "by_lesson":
            continue
        rec_total = len(HOMEWORK_LESSONS.get(rec_grade, {}))
        wrt_total = len(HOMEWORK_LESSONS.get(wrt_grade, {}))
        rec_pct = round((p["recognition_lesson"] - 1) / rec_total * 100) if rec_total > 0 else 0
        wrt_pct = round((p["writing_lesson"] - 1) / wrt_total * 100) if wrt_total > 0 else 0
        overall_pct = round((rec_pct + wrt_pct) / 2)
        progress.append({
            "grade": p["grade"],
            "grade_short": grade_short_name(p["grade"]),
            "recognition_grade": rec_grade,
            "writing_grade": wrt_grade,
            "recognition_lesson": p["recognition_lesson"],
            "writing_lesson": p["writing_lesson"],
            "rec_total_lessons": rec_total,
            "wrt_total_lessons": wrt_total,
            "total_lessons": max(rec_total, wrt_total),
            "recognition_pct": rec_pct,
            "writing_pct": wrt_pct,
            "overall_pct": overall_pct,
            "active": p["active"],
            "mode": p_mode,
        })

    # Also include recent history (last 7 days)
    week_ago = (_today() - timedelta(days=7)).isoformat()
    history = db.execute(
        """SELECT date, type, grade, lesson_num, mode, status, total_questions, correct_answers, time_spent
           FROM daily_assignments WHERE user_id = %s AND date >= %s
           ORDER BY date DESC, type""",
        (session["user_id"], week_ago),
    ).fetchall()

    return jsonify({"progress": progress, "history": [dict(r) for r in history]})


# --- Admin Homework Routes ---

@app.route("/api/admin/homework/plan", methods=["POST"])
def admin_homework_plan():
    """Create or update a homework plan for a user.

    mode = 'by_lesson'   — recognition_lesson/writing_lesson are lesson numbers
    mode = 'book_review' — recognition_lesson/writing_lesson are day numbers 1..7
                           (content comes from get_book_review_split)
    """
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    data = request.get_json(force=True, silent=True)
    if not data:
        return jsonify({"error": "无效的请求数据"}), 400
    try:
        user_id = int(data.get("user_id"))
        rec_lesson = int(data.get("recognition_lesson", 1) or 1)
        wrt_lesson = int(data.get("writing_lesson", 1) or 1)
    except (TypeError, ValueError):
        return jsonify({"error": "参数无效"}), 400
    grade = data.get("grade", "")
    mode = data.get("mode", "by_lesson")

    if grade not in HOMEWORK_LESSONS:
        return jsonify({"error": f"无效年级: {grade}"}), 400
    if mode not in ("by_lesson", "book_review"):
        return jsonify({"error": f"无效模式: {mode}"}), 400
    if mode == "book_review":
        if not (1 <= rec_lesson <= BOOK_REVIEW_DAYS) or not (1 <= wrt_lesson <= BOOK_REVIEW_DAYS):
            return jsonify({"error": f"分册复习的天数需在 1-{BOOK_REVIEW_DAYS} 之间"}), 400
    else:
        total_lessons = len(HOMEWORK_LESSONS.get(grade, {}))
        if not (1 <= rec_lesson <= total_lessons) or not (1 <= wrt_lesson <= total_lessons):
            return jsonify({"error": f"{grade} 共 {total_lessons} 课，课号需在 1-{total_lessons} 之间"}), 400

    db = get_db()
    with _user_homework_lock(db, user_id):
        # Keep one active plan per mode, allowing by-lesson homework and book
        # review homework to be assigned at the same time.
        db.execute("UPDATE homework_plans SET active = 0 WHERE user_id = %s AND mode = %s", (user_id, mode))
        # Delete pending assignments of this mode (today's and carried-over
        # ones) so the new plan takes effect immediately.
        today = _today_str()
        db.execute(
            "DELETE FROM daily_assignments WHERE user_id = %s AND date <= %s AND status = 'pending' AND mode = %s",
            (user_id, today, mode),
        )
        # Create new plan with separate grade tracking for each type
        db.execute(
            "INSERT INTO homework_plans (user_id, grade, recognition_lesson, writing_lesson, recognition_grade, writing_grade, mode) VALUES (%s, %s, %s, %s, %s, %s, %s)",
            (user_id, grade, rec_lesson, wrt_lesson, grade, grade, mode),
        )
        db.commit()
    return jsonify({"ok": True})


@app.route("/api/admin/homework/repeat", methods=["POST"])
def admin_homework_repeat():
    """Repeat an assignment - create a copy for tomorrow with same lesson."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    data = request.get_json(force=True, silent=True)
    if not data:
        return jsonify({"error": "无效的请求数据"}), 400
    assignment_id = data.get("assignment_id")

    db = get_db()
    assignment = db.execute("SELECT * FROM daily_assignments WHERE id = %s", (assignment_id,)).fetchone()
    if not assignment:
        return jsonify({"error": "作业不存在"}), 404

    # Create repeat for tomorrow
    tomorrow = (_today() + timedelta(days=1)).isoformat()
    asn_mode = assignment["mode"] if "mode" in assignment.keys() else "by_lesson"
    # Remove any existing assignment of same type and mode for tomorrow
    db.execute(
        "DELETE FROM daily_assignments WHERE user_id = %s AND date = %s AND type = %s AND mode = %s",
        (assignment["user_id"], tomorrow, assignment["type"], asn_mode),
    )
    db.execute(
        "INSERT INTO daily_assignments (user_id, date, type, grade, lesson_num, mode) VALUES (%s, %s, %s, %s, %s, %s)",
        (assignment["user_id"], tomorrow, assignment["type"], assignment["grade"], assignment["lesson_num"], asn_mode),
    )
    # Roll back the lesson advancement (by_lesson only — book_review never
    # auto-advanced, so nothing to roll back).
    plan = db.execute(
        "SELECT * FROM homework_plans WHERE user_id = %s AND active = 1 AND mode = %s ORDER BY id DESC LIMIT 1",
        (assignment["user_id"], asn_mode),
    ).fetchone()
    if plan and asn_mode != "book_review":
        if assignment["type"] == "recognition":
            db.execute(
                "UPDATE homework_plans SET recognition_lesson = %s, recognition_grade = %s WHERE id = %s",
                (assignment["lesson_num"], assignment["grade"], plan["id"]),
            )
        else:
            db.execute(
                "UPDATE homework_plans SET writing_lesson = %s, writing_grade = %s WHERE id = %s",
                (assignment["lesson_num"], assignment["grade"], plan["id"]),
            )
    db.commit()
    return jsonify({"ok": True})


@app.route("/api/admin/homework/overview")
def admin_homework_overview():
    """Get all users' homework status for admin."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    today = _today_str()

    users = db.execute("SELECT id, username FROM users").fetchall()
    result = []
    for u in users:
        plans = _active_homework_plans(db, u["id"])
        if not plans:
            continue

        assignments = db.execute(
            """SELECT * FROM daily_assignments
               WHERE user_id = %s AND date = %s
               ORDER BY CASE mode
                          WHEN 'by_lesson' THEN 0
                          WHEN 'book_review' THEN 1
                          ELSE 2
                        END,
                        type, id""",
            (u["id"], today),
        ).fetchall()

        for plan in plans:
            plan_info = _homework_plan_info(plan)
            p_mode = plan_info["mode"]
            plan_assignments = [
                dict(a) for a in assignments
                if (a["mode"] if "mode" in a.keys() else "by_lesson") == p_mode
            ]
            result.append({
                "user_id": u["id"],
                "username": u["username"],
                **plan_info,
                "today_assignments": plan_assignments,
            })

    # Get available grades info
    grades_info = []
    for g in GRADE_ORDER:
        if g in HOMEWORK_LESSONS:
            grades_info.append({"grade": g, "short": grade_short_name(g), "total_lessons": len(HOMEWORK_LESSONS[g])})

    return jsonify({"users": result, "grades": grades_info})


@app.route("/api/admin/user/<int:user_id>/daily_log")
def admin_user_daily_log(user_id):
    """Get daily activity log for a user (homework + game sessions)."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    days = max(1, min(_int_or(request.args.get("days"), 14), 366))
    start_date = (_today() - timedelta(days=days)).isoformat()

    # Homework records
    hw_rows = db.execute(
        """SELECT date, type, grade, lesson_num, status, total_questions, correct_answers, time_spent
           FROM daily_assignments WHERE user_id = %s AND date >= %s
           ORDER BY date DESC, type""",
        (user_id, start_date),
    ).fetchall()

    # Game session records (scores)
    game_rows = db.execute(
        f"""SELECT {_local_date_sql('created_at')} as date, grade, mode, total_questions, correct_answers, score
           FROM scores WHERE user_id = %s AND {_local_date_sql('created_at')} >= %s
           ORDER BY created_at DESC""",
        (user_id, start_date),
    ).fetchall()

    # Coin transactions per day+source (for "每日记录" coin column)
    coin_rows = db.execute(
        f"""SELECT {_local_date_sql('created_at')} as date, source,
                  COALESCE(SUM(CASE WHEN amount > 0 THEN amount ELSE 0 END), 0) as earned,
                  COALESCE(SUM(CASE WHEN amount < 0 THEN -amount ELSE 0 END), 0) as spent
           FROM coin_transactions
           WHERE user_id = %s AND {_local_date_sql('created_at')} >= %s
           GROUP BY {_local_date_sql('created_at')}, source""",
        (user_id, start_date),
    ).fetchall()
    exchange_rows = db.execute(
        """SELECT exchange_date as date, coins, minutes, created_at
           FROM exchange_records
           WHERE user_id = %s AND exchange_date >= %s
           ORDER BY exchange_date DESC, created_at DESC, id DESC""",
        (user_id, start_date),
    ).fetchall()
    usage_rows = db.execute(
        """SELECT id, usage_date as date, minutes, purpose, source_exchange_id, created_at
           FROM game_usage_records
           WHERE user_id = %s AND usage_date >= %s AND voided_at IS NULL
           ORDER BY usage_date DESC, created_at DESC, id DESC""",
        (user_id, start_date),
    ).fetchall()

    # Group by date (normalize keys to strings for consistent merging)
    daily_log = {}
    def _ensure(d):
        if d not in daily_log:
            daily_log[d] = {
                "date": d, "homework": [], "games": [], "exchanges": [], "game_usage": [],
                "coins": {"game": 0, "homework": 0, "shop": 0, "admin": 0, "net": 0},
            }
        return daily_log[d]

    for row in hw_rows:
        _ensure(str(row["date"]))["homework"].append(dict(row))
    for row in game_rows:
        _ensure(str(row["date"]))["games"].append(dict(row))
    for row in exchange_rows:
        _ensure(str(row["date"]))["exchanges"].append(dict(row))
    for row in usage_rows:
        _ensure(str(row["date"]))["game_usage"].append(dict(row))
    for row in coin_rows:
        d = str(row["date"])
        bucket = _ensure(d)["coins"]
        src = row["source"]
        if src == "shop":
            bucket["shop"] += row["spent"]
            bucket["net"] -= row["spent"]
        elif src in ("game", "homework", "admin"):
            bucket[src] += row["earned"]
            bucket["net"] += row["earned"]

    # Sort by date descending
    result = sorted(daily_log.values(), key=lambda x: x["date"], reverse=True)
    return jsonify({"daily_log": result})


@app.route("/api/admin/user/<int:user_id>/game_usage_records", methods=["POST"])
def admin_add_game_usage_record(user_id):
    """Add a manual game usage record for a user."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    data = _json_body()
    usage_date = str(data.get("date") or "").strip()
    purpose = str(data.get("purpose") or "").strip()
    try:
        minutes = int(data.get("minutes") or 0)
    except (TypeError, ValueError):
        minutes = 0

    if not usage_date:
        usage_date = _today_str()
    try:
        datetime.strptime(usage_date, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "日期格式需要是 YYYY-MM-DD"}), 400
    if minutes <= 0:
        return jsonify({"error": "请输入游戏使用分钟数"}), 400
    if not purpose:
        return jsonify({"error": "请选择或输入目的"}), 400

    db = get_db()
    user = db.execute("SELECT id FROM users WHERE id = %s", (user_id,)).fetchone()
    if not user:
        return jsonify({"error": "用户不存在"}), 404
    db.execute(
        """INSERT INTO game_usage_records
              (user_id, usage_date, minutes, purpose, affects_balance)
           VALUES (%s, %s, %s, %s, 1)""",
        (user_id, usage_date, minutes, purpose),
    )
    db.execute(
        "UPDATE users SET game_minutes = GREATEST(game_minutes - %s, 0) WHERE id = %s",
        (minutes, user_id),
    )
    db.commit()
    return jsonify({"ok": True})


@app.route("/api/admin/user/<int:user_id>/game_usage_records/<int:record_id>", methods=["DELETE"])
def admin_void_game_usage_record(user_id, record_id):
    """Void a game usage record; balance is restored only when it had affected it."""
    if not _is_admin():
        return jsonify({"error": "无管理员权限"}), 403

    db = get_db()
    record = db.execute(
        """SELECT id, minutes, affects_balance, voided_at
           FROM game_usage_records
           WHERE id = %s AND user_id = %s""",
        (record_id, user_id),
    ).fetchone()
    if not record:
        return jsonify({"error": "使用记录不存在"}), 404
    if record["voided_at"] is not None:
        return jsonify({"ok": True})

    db.execute(
        """UPDATE game_usage_records
           SET voided_at = CURRENT_TIMESTAMP, void_reason = %s
           WHERE id = %s AND user_id = %s""",
        ("管理员撤销", record_id, user_id),
    )
    if record["affects_balance"]:
        db.execute(
            "UPDATE users SET game_minutes = game_minutes + %s WHERE id = %s",
            (record["minutes"], user_id),
        )
    db.commit()
    return jsonify({"ok": True})


# --- TTS (edge-tts) ---
# Login required, short Chinese text only, per-user rate limits. Generated
# audio is cached in memory (LRU) and on disk, so every character is
# synthesized once; all synthesis runs on one long-lived event loop thread
# per worker process (no asyncio.run per request) with a timeout, and
# concurrent requests for the same clip share one synthesis.
import threading as _tts_threading  # noqa: E402
from collections import OrderedDict as _TtsOrderedDict  # noqa: E402

TTS_VERSION = "2"           # bump when voice/rate changes (clients send ?v=)
TTS_MAX_CHARS = 12          # single characters and short context words
TTS_TIMEOUT_SECONDS = 15
_TTS_TEXT_RE = re.compile(r"^[\u3400-\u9fff\uf900-\ufaff，。！？、～]+$")
_TTS_MEM_MAX = 512
_TTS_DISK_MAX_FILES = 20000
_TTS_CACHE_DIR = os.environ.get("TTS_CACHE_DIR") or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), ".tts_cache")
_tts_mem_cache = _TtsOrderedDict()
_tts_lock = _tts_threading.Lock()
_tts_inflight: dict = {}
_tts_loop_state = {"loop": None, "pid": None}
_tts_disk_state = {"count": None}


def _tts_event_loop():
    with _tts_lock:
        loop = _tts_loop_state["loop"]
        if loop is None or loop.is_closed() or _tts_loop_state["pid"] != os.getpid():
            loop = asyncio.new_event_loop()
            _tts_threading.Thread(target=loop.run_forever, name="tts-loop", daemon=True).start()
            _tts_loop_state["loop"] = loop
            _tts_loop_state["pid"] = os.getpid()
        return loop


def _tts_cache_key(text, elongate):
    return hashlib.sha256(f"{TTS_VERSION}|{int(bool(elongate))}|{text}".encode("utf-8")).hexdigest()


def _tts_disk_path(key):
    return os.path.join(_TTS_CACHE_DIR, key[:2], key + ".mp3")


def _tts_disk_get(key):
    try:
        with open(_tts_disk_path(key), "rb") as f:
            data = f.read()
        return data or None
    except OSError:
        return None


def _tts_disk_put(key, data):
    try:
        if _tts_disk_state["count"] is None:
            count = 0
            if os.path.isdir(_TTS_CACHE_DIR):
                for _root, _dirs, files in os.walk(_TTS_CACHE_DIR):
                    count += len(files)
            _tts_disk_state["count"] = count
        if _tts_disk_state["count"] >= _TTS_DISK_MAX_FILES:
            return
        path = _tts_disk_path(key)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = f"{path}.{os.getpid()}.tmp"
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, path)
        _tts_disk_state["count"] += 1
    except OSError:
        pass


def _tts_mem_put(key, data):
    with _tts_lock:
        _tts_mem_cache[key] = data
        _tts_mem_cache.move_to_end(key)
        while len(_tts_mem_cache) > _TTS_MEM_MAX:
            _tts_mem_cache.popitem(last=False)


def _tts_synthesize(text, elongate):
    spoken_text = "，".join([text + "～～～～"] * 3) if elongate else text

    async def generate_audio():
        rate = "-70%" if elongate else "-30%"
        communicate = edge_tts.Communicate(spoken_text, voice="zh-CN-YunyangNeural", rate=rate, volume="+50%")
        buf = io.BytesIO()
        async for chunk in communicate.stream():
            if chunk["type"] == "audio":
                buf.write(chunk["data"])
        return buf.getvalue()

    fut = asyncio.run_coroutine_threadsafe(generate_audio(), _tts_event_loop())
    try:
        return fut.result(timeout=TTS_TIMEOUT_SECONDS)
    except BaseException:
        fut.cancel()
        raise


_tts_known = {"texts": None}
_TTS_PIECE_RE = re.compile(r"[\u3400-\u9fff\uf900-\ufaff]+")


def _tts_known_text(text):
    """True for text the app itself can ask to speak (characters, words and
    example words of the built-in data). Only those are cached on disk, so
    arbitrary user text cannot fill the disk cache."""
    known = _tts_known["texts"]
    if known is None:
        found = set()

        def walk(value, depth=0):
            if depth > 8:
                return
            if isinstance(value, str):
                for piece in _TTS_PIECE_RE.findall(value):
                    if len(piece) <= TTS_MAX_CHARS:
                        found.add(piece)
            elif isinstance(value, dict):
                for k, v in value.items():
                    walk(k, depth + 1)
                    walk(v, depth + 1)
            elif isinstance(value, (list, tuple, set, frozenset)):
                for v in value:
                    walk(v, depth + 1)

        walk(CHARACTERS)
        walk(HOMEWORK_LESSONS)
        walk(MULTI_PINYIN_EXAMPLES)
        walk(HOMOPHONE_HINTS)
        known = _tts_known["texts"] = frozenset(found)
    return text in known


def _tts_audio(text, elongate, persist=True):
    """Cached audio bytes for (text, elongate); raises on synthesis failure."""
    key = _tts_cache_key(text, elongate)
    with _tts_lock:
        data = _tts_mem_cache.get(key)
        if data is not None:
            _tts_mem_cache.move_to_end(key)
            return key, data
    data = _tts_disk_get(key)
    if data is not None:
        _tts_mem_put(key, data)
        return key, data
    with _tts_lock:
        waiter = _tts_inflight.get(key)
        owner = waiter is None
        if owner:
            waiter = {"event": _tts_threading.Event(), "data": None, "error": None}
            _tts_inflight[key] = waiter
    if not owner:
        waiter["event"].wait(TTS_TIMEOUT_SECONDS + 1)
        if waiter["data"]:
            return key, waiter["data"]
        raise RuntimeError(waiter["error"] or "tts failed")
    try:
        data = _tts_synthesize(text, elongate)
        if not data:
            raise RuntimeError("empty audio")
        waiter["data"] = data
        _tts_mem_put(key, data)
        if persist:
            _tts_disk_put(key, data)
        return key, data
    except Exception as e:
        waiter["error"] = str(e) or e.__class__.__name__
        raise
    finally:
        with _tts_lock:
            _tts_inflight.pop(key, None)
        waiter["event"].set()


@app.route("/api/tts")
def tts():
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    text = request.args.get("text", "").strip()
    if not text:
        return jsonify({"error": "缺少文字"}), 400
    if len(text) > TTS_MAX_CHARS or not _TTS_TEXT_RE.match(text):
        return jsonify({"error": "只支持朗读简短的汉字"}), 400
    if _rate_limited(_rate_key("tts"), 240, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429

    elongate = request.args.get("elongate", "false") == "true"
    key = _tts_cache_key(text, elongate)
    with _tts_lock:
        cached = key in _tts_mem_cache
    if not cached and not os.path.exists(_tts_disk_path(key)):
        if _rate_limited(_rate_key("tts_synth"), 60, 60):
            return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    try:
        key, audio_data = _tts_audio(text, elongate, persist=_tts_known_text(text))
    except Exception as e:
        app.logger.warning("tts failed for %r: %s", text, e)
        return jsonify({"error": "语音暂时无法播放，请稍后再试"}), 502
    resp = Response(audio_data, mimetype="audio/mpeg")
    if request.args.get("v") == TTS_VERSION:
        resp.headers["Cache-Control"] = "private, max-age=31536000, immutable"
    else:
        resp.headers["Cache-Control"] = "private, max-age=86400"
    resp.set_etag(key)
    return resp.make_conditional(request)


# ---------------------------------------------------------------------------
# 看字读音 (read_aloud): server-side ASR (asr.py, Vosk + closed grammar).
# Only /api/asr/read_aloud can settle a read_aloud attempt as correct or
# wrong. The tries of an attempt are kept on its question_attempts row
# (asr_tries, asr_log), never in the client-held cookie session.
# ---------------------------------------------------------------------------
import asr as _asr  # noqa: E402
import logging as _logging  # noqa: E402

_asr_log = _logging.getLogger("hanzi_game.asr")

READ_ALOUD_ASR_MESSAGES = {
    "correct": "读对了！",
    "correct_after_miss": "读对了！刚才没读准，这题不计连击",
    "practice_correct": "读对了！这个字只做练习，不计连击",
    "tone_retry": "声调再注意一下，听一听再读一次",
    "tone_final": "声调还不太对，这题不计连击",
    "wrong_retry": "再读一次",
    "wrong_final": "读错了",
    "wrong_then_unclear": "读错了",
    "miss_final": "还没读准，这题不计连击",
    "unclear_retry": "没听清，请只读这一个字",
    "unclear_final": "没听清，这题不计连击",
    "too_many_tries": "这题不计连击",
    "unsupported": "这个字暂不支持朗读评测，不计连击",
    "no_speech": "没听到声音，请大声一点再读",
}
_READ_ALOUD_LOG_MAX = 20


def _read_aloud_target(expected):
    expected = expected or {}
    char = str(expected.get("answer_char") or expected.get("question") or "")
    return char, str(expected.get("answer") or "")


def _read_aloud_gradable(char, pinyin):
    """True when server ASR is available and can grade (char, pinyin) fairly."""
    checker = _asr.get_checker()
    if checker is None or not char or not pinyin:
        return False
    try:
        return checker.gradable(char, pinyin)
    except Exception:
        _asr_log.exception("read-aloud grammar failed for %s %s", char, pinyin)
        return False


def _read_aloud_attempt_gradable(expected):
    return _read_aloud_gradable(*_read_aloud_target(expected))


def _prefer_gradable_read_aloud(result, avoid, regenerate):
    """With server ASR on, prefer questions its grammar can grade fairly
    (some 多音字 / neutral-tone pairs cannot); they stay as practice."""
    if "error" in result or _asr.get_checker() is None:
        return result
    fallback = None
    candidate = result
    for i in range(20):
        if "error" in candidate:
            break
        if _read_aloud_gradable(candidate.get("answer_char") or candidate.get("question"), candidate.get("answer")):
            if (candidate.get("answer") or candidate.get("question")) not in avoid:
                candidate["asr_gradable"] = True
                return candidate
            fallback = fallback or candidate
        if i < 19:
            candidate = regenerate()
    chosen = fallback or result
    chosen["asr_gradable"] = fallback is not None
    return chosen


@app.route("/api/asr/status")
def asr_status():
    st = _asr.status()
    return jsonify({
        "available": st["available"],
        "engine": st["engine"],
        "max_seconds": st["max_seconds"],
        "reason": st.get("reason", ""),
    })


def _read_aloud_replay(db, user_id, attempt_id):
    """Stored result of an attempt that is no longer open (changes nothing)."""
    result = _settle_attempt(db, user_id, attempt_id, outcome="neutral")
    result.pop("_http_status", None)
    result.update({"final": True, "verdict": None})
    return result


@app.route("/api/asr/read_aloud", methods=["POST"])
def asr_read_aloud():
    """Grade one recorded reading of a read_aloud attempt.

    multipart/form-data: audio (WAV, 16 kHz mono s16le, <= 6 s), attempt_id.
    The target comes from the attempt row. Non-final tries return
    {final: false, verdict, asr_message}; a final try settles the attempt
    through _settle_attempt and returns its streak payload as well.
    """
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    user_id = session["user_id"]
    if _rate_limited(f"asr:{user_id}", 40, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    length = request.content_length
    if length is None or length > _asr.MAX_UPLOAD_BYTES:
        return jsonify({"error": "录音太长"}), 413
    checker = _asr.get_checker()
    if checker is None:
        return jsonify({"error": "朗读评测暂不可用", "available": False}), 503

    attempt_id = _parse_attempt_id(request.form.get("attempt_id"))
    db = get_db()
    att = db.execute(
        "SELECT id, mode, status, expected FROM question_attempts WHERE id = %s AND user_id = %s",
        (attempt_id, user_id),
    ).fetchone() if attempt_id else None
    if not att or att["mode"] != "read_aloud":
        return jsonify({"error": STALE_CLIENT_MESSAGE, "stale": True}), 409
    if att["status"] != "issued":
        return jsonify(_read_aloud_replay(db, user_id, attempt_id)), 409

    upload = request.files.get("audio")
    if upload is None:
        return jsonify({"error": "缺少录音"}), 400
    raw = upload.read(_asr.MAX_UPLOAD_BYTES + 1)
    if len(raw) > _asr.MAX_UPLOAD_BYTES:
        return jsonify({"error": "录音太长"}), 413
    try:
        pcm = _asr.read_wav(raw)
    except ValueError as e:
        return jsonify({"error": f"录音格式有误：{e}"}), 400

    char, pinyin = _read_aloud_target(att["expected"])
    voiced = _asr.voiced_ms(pcm)
    base_payload = {"attempt_id": attempt_id, "target_pinyin": pinyin, "voiced_ms": voiced}
    if voiced < _asr.MIN_VOICED_MS:
        # Silence is not a try: nothing to settle, nothing to count.
        base_payload.update({
            "verdict": "no_speech", "final": False, "counted": False,
            "asr_message": READ_ALOUD_ASR_MESSAGES["no_speech"],
        })
        return jsonify(base_payload)
    try:
        r = checker.check(pcm, char, pinyin)
    except Exception:
        _asr_log.exception("read-aloud decode failed (attempt %s)", attempt_id)
        return jsonify({"error": "朗读评测出错，请再读一次", "available": True}), 503

    # Same lock order as _settle_attempt: user row, then attempt row.
    db.execute("SELECT id FROM users WHERE id = %s FOR UPDATE", (user_id,))
    row = db.execute(
        "SELECT status, asr_tries, asr_log FROM question_attempts WHERE id = %s AND user_id = %s FOR UPDATE",
        (attempt_id, user_id),
    ).fetchone()
    if not row or row["status"] != "issued":
        db.rollback()
        return jsonify(_read_aloud_replay(db, user_id, attempt_id)), 409
    history = [e for e in (row["asr_log"] or []) if isinstance(e, dict) and e.get("counted")]
    current = {"v": r["verdict"], "py": r["heard_pinyin"]}
    if r["verdict"] == "unsupported":
        final, outcome, reason = True, "neutral", "unsupported"
    else:
        final, outcome, reason = _asr.decide(history, current, r["gradable"])
    entry = {
        "v": r["verdict"], "py": r["heard_pinyin"], "heard": r["heard"], "counted": True,
        "reason": reason, "voiced_ms": voiced, "decode_ms": r.get("decode_ms"),
        "gradable": r["gradable"], "at": _now().isoformat(timespec="seconds"),
    }
    db.execute(
        """UPDATE question_attempts
           SET asr_tries = asr_tries + 1,
               asr_log = CASE WHEN jsonb_array_length(asr_log) < %s THEN asr_log || %s ELSE asr_log END
           WHERE id = %s""",
        (_READ_ALOUD_LOG_MAX, Jsonb([entry]), attempt_id),
    )
    base_payload.update({
        "verdict": r["verdict"], "heard_pinyin": r["heard_pinyin"], "final": final,
        "counted": True, "reason": reason, "tries": (row["asr_tries"] or 0) + 1,
        "gradable": r["gradable"], "decode_ms": r.get("decode_ms"),
        "asr_message": READ_ALOUD_ASR_MESSAGES.get(reason, ""),
    })
    if not final:
        db.commit()
        return jsonify(base_payload)
    result = _settle_attempt(
        db, user_id, attempt_id, outcome=outcome,
        answer=r["heard_pinyin"] or r["heard"] or "",
        note=f"asr:{reason}",
        server_correct=(r["verdict"] == "correct") if r["gradable"] else None,
    )
    http_status = result.pop("_http_status", None)
    if http_status:
        return jsonify(result), http_status
    result.update(base_payload)
    return jsonify(result)


@app.route("/api/check_pronunciation", methods=["POST"])
def check_pronunciation():
    """Practice-only check of browser (Web Speech) transcripts, used when
    server ASR is unavailable. Tone-aware; never touches the streak.

    Body: {recognized: [alternatives], attempt_id}. The target comes from the
    read_aloud attempt (legacy clients may still send target_pinyin).
    """
    if "user_id" not in session:
        return jsonify({"error": "未登录"}), 401
    user_id = session["user_id"]
    if _rate_limited(f"pron:{user_id}", 60, 60):
        return jsonify({"error": "请求过于频繁，请稍后再试"}), 429
    data = request.get_json(force=True, silent=True)
    if not isinstance(data, dict):
        return jsonify({"error": "无效的请求数据"}), 400
    recognized = data.get("recognized")
    if isinstance(recognized, str):
        recognized = [recognized]
    if not isinstance(recognized, list):
        recognized = []
    recognized = [str(t)[:40] for t in recognized[:3] if isinstance(t, (str, int, float))]

    char, pinyin = "", ""
    attempt_id = _parse_attempt_id(data.get("attempt_id"))
    if attempt_id:
        att = get_db().execute(
            "SELECT mode, expected FROM question_attempts WHERE id = %s AND user_id = %s",
            (attempt_id, user_id),
        ).fetchone()
        if att and att["mode"] == "read_aloud":
            char, pinyin = _read_aloud_target(att["expected"])
    if not pinyin:
        pinyin = str(data.get("target_pinyin") or "")[:12]
        char = str(data.get("target_char") or "")[:1]
    if not pinyin:
        return jsonify({"error": "缺少题目"}), 400
    result = _asr.judge_transcripts(recognized, char, pinyin, char in MULTI_PINYIN)
    result["correct"] = result["verdict"] == "correct"
    result["matched"] = result["heard"]
    result["pinyin"] = result["heard_pinyin"]
    result["target_pinyin"] = pinyin
    result["practice"] = True
    return jsonify(result)


if __name__ == "__main__":
    app.run(debug=False, host="127.0.0.1", port=5001)
