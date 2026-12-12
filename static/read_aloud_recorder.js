// 看字读音 recorder: microphone -> one utterance -> 16 kHz mono 16-bit WAV.
// No Google/Web Speech dependency; the WAV is graded by POST /api/asr/read_aloud.
//
// Needs getUserMedia + Web Audio in a secure context (https:// or localhost).
//   const rec = new ReadAloudRecorder({ onState, onLevel });
//   await rec.init();                 // first call from a tap (iOS needs a user gesture)
//   const wav = await rec.recordUtterance();   // Blob, or null (no speech / cancelled)
//   rec.cancel();                     // stop listening (pending recordUtterance -> null)
//   rec.close();                      // release the microphone
(function (root) {
  "use strict";

  class ReadAloudRecorder {
    constructor(opts = {}) {
      this.targetRate = 16000;
      this.maxMs = opts.maxMs || 4000;           // hard stop after speech started
      this.noSpeechMs = opts.noSpeechMs || 6000; // give up when nothing is heard
      this.trailMs = opts.trailMs || 700;        // silence that ends the utterance
      this.preRollMs = 300;
      this.onState = opts.onState || (() => {});
      this.onLevel = opts.onLevel || (() => {});
      this.ctx = null; this.stream = null; this.node = null; this.src = null;
      this._sink = null;
      this._finish = null;
    }

    static supported() {
      const g = typeof window !== "undefined" ? window : {};
      return !!(g.navigator && g.navigator.mediaDevices && g.navigator.mediaDevices.getUserMedia &&
                (g.AudioContext || g.webkitAudioContext) && g.isSecureContext);
    }

    // True while the microphone stream is usable.
    isOpen() {
      if (!this.ctx || !this.stream || this.ctx.state === "closed") return false;
      return this.stream.getAudioTracks().some(t => t.readyState === "live");
    }

    async init() {
      if (this.ctx && !this.isOpen()) this.close();
      if (this.ctx) {
        if (this.ctx.state === "suspended") await this.ctx.resume();
        return;
      }
      const AC = window.AudioContext || window.webkitAudioContext;
      // Create the context inside the tap handler, before awaiting anything (iOS).
      const ctx = new AC();
      let stream;
      try {
        stream = await navigator.mediaDevices.getUserMedia({
          audio: { channelCount: 1, echoCancellation: true, noiseSuppression: true, autoGainControl: true },
        });
      } catch (e) {
        try { ctx.close(); } catch (e2) {}
        throw e;
      }
      this.ctx = ctx;
      this.stream = stream;
      if (ctx.state === "suspended") await ctx.resume();
      this.src = ctx.createMediaStreamSource(stream);
      const onChunk = (f32) => { if (this._sink) this._sink(f32); };
      let node = null;
      if (ctx.audioWorklet && typeof AudioWorkletNode !== "undefined") {
        try {
          const code = `class ReadAloudTap extends AudioWorkletProcessor {
            process(inputs) { const ch = inputs[0] && inputs[0][0]; if (ch) this.port.postMessage(ch.slice(0)); return true; }
          } registerProcessor("read-aloud-tap", ReadAloudTap);`;
          const url = URL.createObjectURL(new Blob([code], { type: "application/javascript" }));
          await ctx.audioWorklet.addModule(url);
          URL.revokeObjectURL(url);
          node = new AudioWorkletNode(ctx, "read-aloud-tap");
          node.port.onmessage = (e) => onChunk(e.data);
          this.src.connect(node);
        } catch (e) {
          node = null;
        }
      }
      if (!node) {                               // older Safari: ScriptProcessor
        node = ctx.createScriptProcessor(4096, 1, 1);
        node.onaudioprocess = (e) => onChunk(new Float32Array(e.inputBuffer.getChannelData(0)));
        this.src.connect(node);
        node.connect(ctx.destination);           // only runs while connected (outputs silence)
      }
      this.node = node;
    }

    // Resolve with a WAV Blob of one utterance, or null (no speech / cancelled).
    recordUtterance() {
      this.cancel();
      const rate = this.ctx.sampleRate;
      const frameLen = Math.round(rate * 0.02);  // 20 ms VAD frames
      const preRollFrames = Math.ceil(this.preRollMs / 20);
      let pending = new Float32Array(0);
      const frames = [];
      let noiseFloor = null, speechStart = -1, lastVoice = -1, voicedRun = 0;
      const now = () => (typeof performance !== "undefined" ? performance.now() : Date.now());
      const t0 = now();
      this.onState("listening");
      return new Promise((resolve) => {
        const finish = (hadSpeech) => {
          if (this._finish !== finish) return;
          this._sink = null;
          this._finish = null;
          if (noiseFloor !== null) this._lastFloor = Math.min(noiseFloor, 0.01);
          if (!hadSpeech) { resolve(null); return; }
          const from = Math.max(0, speechStart - preRollFrames);
          const to = Math.min(frames.length, lastVoice + Math.ceil(300 / 20));
          const pcm = concat(frames.slice(from, to));
          this.onState("processing");
          resolve(encodeWav(downsample(pcm, rate, this.targetRate), this.targetRate));
        };
        this._finish = finish;
        this._sink = (chunk) => {
          const merged = new Float32Array(pending.length + chunk.length);
          merged.set(pending); merged.set(chunk, pending.length);
          let off = 0;
          while (merged.length - off >= frameLen) {
            const fr = merged.subarray(off, off + frameLen); off += frameLen;
            frames.push(fr.slice(0));
            let s = 0; for (let i = 0; i < fr.length; i++) s += fr[i] * fr[i];
            const rms = Math.sqrt(s / fr.length);
            this.onLevel(Math.min(1, rms * 8));
            const idx = frames.length - 1;
            // The first 200 ms calibrate the noise floor, but a child who is
            // already talking must not be learned as "noise": loud frames are
            // left out of calibration and the floor is capped.
            if (idx < 10 && rms <= 0.02) { noiseFloor = noiseFloor === null ? rms : Math.min(noiseFloor * 0.7 + rms * 0.3, rms * 2); continue; }
            if (noiseFloor === null) noiseFloor = this._lastFloor || 0.003;
            noiseFloor = Math.min(noiseFloor, 0.01);
            const thr = Math.max(0.012, noiseFloor * 3.5);
            if (rms > thr) {
              voicedRun++;
              if (voicedRun >= 3 && speechStart < 0) { speechStart = idx - 2; this.onState("speaking"); }
              lastVoice = idx;
            } else {
              voicedRun = 0;
              if (speechStart < 0) noiseFloor = noiseFloor * 0.95 + rms * 0.05;  // track slowly
            }
          }
          pending = merged.slice(off);
          if (speechStart >= 0 && (frames.length - 1 - lastVoice) * 20 >= this.trailMs) return finish(true);
          if (speechStart >= 0 && (frames.length - speechStart) * 20 >= this.maxMs) return finish(true);
          if (speechStart < 0 && now() - t0 >= this.noSpeechMs) return finish(false);
        };
      });
    }

    // Stop listening; a pending recordUtterance() resolves with null.
    cancel() {
      this._sink = null;
      if (this._finish) this._finish(false);
    }

    close() {
      this.cancel();
      try { if (this.node) this.node.disconnect(); if (this.src) this.src.disconnect(); } catch (e) {}
      if (this.stream) this.stream.getTracks().forEach(t => t.stop());
      if (this.ctx && this.ctx.state !== "closed") { try { this.ctx.close(); } catch (e) {} }
      this.ctx = this.stream = this.node = this.src = null;
    }
  }

  function concat(arrs) {
    let n = 0; for (const a of arrs) n += a.length;
    const out = new Float32Array(n); let o = 0;
    for (const a of arrs) { out.set(a, o); o += a.length; }
    return out;
  }

  // Box filter + decimation (adequate for 44.1/48 kHz -> 16 kHz speech).
  function downsample(x, from, to) {
    if (from === to) return x;
    const ratio = from / to, n = Math.floor(x.length / ratio), out = new Float32Array(n);
    const half = Math.max(1, Math.floor(ratio / 2));
    for (let i = 0; i < n; i++) {
      const c = i * ratio, lo = Math.max(0, Math.floor(c) - half), hi = Math.min(x.length - 1, Math.floor(c) + half);
      let s = 0; for (let j = lo; j <= hi; j++) s += x[j];
      out[i] = s / (hi - lo + 1);
    }
    return out;
  }

  function encodeWav(f32, rate) {
    const buf = new ArrayBuffer(44 + f32.length * 2), v = new DataView(buf);
    const w = (o, s) => { for (let i = 0; i < s.length; i++) v.setUint8(o + i, s.charCodeAt(i)); };
    w(0, "RIFF"); v.setUint32(4, 36 + f32.length * 2, true); w(8, "WAVE"); w(12, "fmt ");
    v.setUint32(16, 16, true); v.setUint16(20, 1, true); v.setUint16(22, 1, true);
    v.setUint32(24, rate, true); v.setUint32(28, rate * 2, true); v.setUint16(32, 2, true);
    v.setUint16(34, 16, true); w(36, "data"); v.setUint32(40, f32.length * 2, true);
    for (let i = 0; i < f32.length; i++) {
      const s = Math.max(-1, Math.min(1, f32[i]));
      v.setInt16(44 + i * 2, s < 0 ? s * 0x8000 : s * 0x7fff, true);
    }
    return new Blob([buf], { type: "audio/wav" });
  }

  root.ReadAloudRecorder = ReadAloudRecorder;
  if (typeof module !== "undefined" && module.exports) {
    module.exports = { ReadAloudRecorder, downsample, encodeWav };
  }
})(typeof window !== "undefined" ? window : globalThis);
