import { deflateSync, inflateSync } from 'node:zlib';

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c;
}

export function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

export function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

export function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

export function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
  }
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

export function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

export function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

export function wrapZlib(deflateStream, raw) {
  const out = new Uint8Array(2 + deflateStream.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(deflateStream, 2);
  new DataView(out.buffer).setUint32(2 + deflateStream.length, adler32(raw));
  return out;
}

export function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
      });
  return { opaque, grey, colours };
}

export function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

export function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

export function paletteForm(rgba, width, height, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  let entries;
  if (order === 'spatial' && colours.length > 2) {
    const base = [...colours].sort((x, y) => {
      const ta = x.rgba[3] === 255 ? 1 : 0;
      const tb = y.rgba[3] === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
      return y.count - x.count || x.word - y.word;
    });
    const m = base.length;
    const idxMap = new Map(base.map((c, i) => [c.word, i]));
    const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, width * height);
    const tmp = new Uint8Array(width * height);
    for (let i = 0; i < tmp.length; i++) tmp[i] = idxMap.get(u32[i]);
    const adj = new Int32Array(m * m);
    for (let y = 0; y < height; y++) {
      const row = y * width;
      for (let x = 0; x < width; x++) {
        const c = tmp[row + x];
        if (x > 0) {
          const l = tmp[row + x - 1];
          if (l !== c) { adj[c * m + l]++; adj[l * m + c]++; }
        }
        if (y > 0) {
          const u = tmp[row - width + x];
          if (u !== c) { adj[c * m + u]++; adj[u * m + c]++; }
        }
      }
    }
    const trans = [];
    const opaq = [];
    for (let i = 0; i < m; i++) {
      if (base[i].rgba[3] !== 255) trans.push(i);
      else opaq.push(i);
    }
    const used = new Uint8Array(m);
    const orderedIdx = [...trans];
    for (const i of trans) used[i] = 1;
    if (opaq.length > 0) {
      let cur = opaq[0];
      used[cur] = 1;
      orderedIdx.push(cur);
      for (let step = 1; step < opaq.length; step++) {
        let best = -1;
        let bestW = -1;
        for (const cand of opaq) {
          if (used[cand]) continue;
          const w = adj[cur * m + cand];
          if (w > bestW) { bestW = w; best = cand; }
        }
        used[best] = 1;
        orderedIdx.push(best);
        cur = best;
      }
    }
    entries = orderedIdx.map((i) => base[i]);
  } else {
    entries = [...colours].sort((x, y) => {
      const ta = x.rgba[3] === 255 ? 1 : 0;
      const tb = y.rgba[3] === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
      if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
      return y.count - x.count || x.word - y.word;
    });
  }

  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = width * height;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    if (prev === null) out.set(cur);
    else for (let i = 0; i < n; i++) out[i] = cur[i] - prev[i];
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const LOG2_LUT = new Float64Array(4096);
for (let i = 1; i < 4096; i++) LOG2_LUT[i] = Math.log2(i);

function rowEntropy(row, hist) {
  hist.fill(0);
  const n = row.length;
  for (let i = 0; i < n; i++) hist[row[i]]++;
  let e = 0;
  for (let b = 0; b < 256; b++) {
    const c = hist[b];
    if (c > 0) e -= c * (c < 4096 ? LOG2_LUT[c] : Math.log2(c));
  }
  return e;
}

export function filterImage(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  if (typeof choice === 'number') {
    for (let y = 0; y < height; y++) {
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      const at = y * (stride + 1);
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
    }
    return raw;
  }

  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = choice === 'pairs' ? new Uint32Array(65536) : null;
  const hist = choice === 'entropy' || choice === 'rolling' ? new Float64Array(256) : null;
  let rollingTotal = 0;
  let prevType = 0;
  let stamp = 0;

  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let best = Infinity;
    let type = 0;
    for (let t = 0; t < 5; t++) {
      const r = trial[t].subarray(1);
      filterRow(t, cur, prev, bpp, r);
      let cost;
      if (choice === 'minsum') cost = signedSum(r);
      else if (choice === 'pairs') cost = pairsOf(r, seen, ++stamp);
      else if (choice === 'entropy') cost = rowEntropy(r, hist);
      else {
        if (y === 0) {
          cost = signedSum(r);
        } else {
          const logTot = Math.log2(rollingTotal + 256);
          let bits = t === prevType ? 0 : 16;
          for (let i = 0; i < stride; i++) {
            const p = hist[r[i]] + 1;
            bits += logTot - (p < 4096 ? LOG2_LUT[p | 0] : Math.log2(p));
          }
          cost = bits;
        }
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
    prevType = type;
    if (choice === 'rolling') {
      const win = trial[type].subarray(1);
      for (let b = 0; b < 256; b++) hist[b] *= 0.875;
      rollingTotal *= 0.875;
      for (let i = 0; i < stride; i++) hist[win[i]] += 1;
      rollingTotal += stride;
    }
  }
  return raw;
}

export function bandBruteFilter(samples, width, height, bpp, bandRows, level = 6) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(bandRows * (stride + 1)));
  for (let y0 = 0; y0 < height; y0 += bandRows) {
    const rows = Math.min(bandRows, height - y0);
    const at0 = y0 * (stride + 1);
    const before = raw.subarray(Math.max(0, at0 - 24576), at0);
    let bestT = 0;
    let bestLen = Infinity;
    for (let t = 0; t < 5; t++) {
      const buf = trials[t].subarray(0, rows * (stride + 1));
      for (let r = 0; r < rows; r++) {
        const y = y0 + r;
        const cur = samples.subarray(y * stride, (y + 1) * stride);
        const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
        buf[r * (stride + 1)] = t;
        filterRow(t, cur, prev, bpp, buf.subarray(r * (stride + 1) + 1, (r + 1) * (stride + 1)));
      }
      const len = deflateSync(buf, before.length ? { level, memLevel: 9, dictionary: before } : { level, memLevel: 9 }).length;
      if (len < bestLen) {
        bestLen = len;
        bestT = t;
      }
    }
    raw.set(trials[bestT].subarray(0, rows * (stride + 1)), at0);
  }
  return raw;
}

export function bruteHystFilter(samples, width, height, bpp, penalty = 8, ctx = 24576) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, (_, t) => {
    const r = new Uint8Array(stride + 1);
    r[0] = t;
    return r;
  });
  let prevT = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - ctx), at);
    let bestT = 0;
    let bestCost = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t].subarray(1));
      const opts = before.length ? { level: 4, memLevel: 9, dictionary: before } : { level: 4, memLevel: 9 };
      const len = deflateSync(trials[t], opts).length + (t === prevT ? 0 : penalty);
      if (len < bestCost) {
        bestCost = len;
        bestT = t;
      }
    }
    raw.set(trials[bestT], at);
    prevT = bestT;
  }
  return raw;
}

export function recombinePlans(plans, width, height, bpp, bandRows = 8) {
  const stride = width * bpp;
  const rowBytes = stride + 1;
  const out = new Uint8Array(height * rowBytes);
  for (let y0 = 0; y0 < height; y0 += bandRows) {
    const rows = Math.min(bandRows, height - y0);
    const at0 = y0 * rowBytes;
    const end = at0 + rows * rowBytes;
    const before = out.subarray(Math.max(0, at0 - 24576), at0);
    let bestPlan = plans[0];
    let bestLen = Infinity;
    for (let p = 0; p < plans.length; p++) {
      // Skip if identical filter bytes to an earlier plan in this band
      let dup = false;
      for (let q = 0; q < p; q++) {
        let same = true;
        for (let r = 0; r < rows; r++) {
          if (plans[p][(y0 + r) * rowBytes] !== plans[q][(y0 + r) * rowBytes]) { same = false; break; }
        }
        if (same) { dup = true; break; }
      }
      if (dup) continue;
      const seg = plans[p].subarray(at0, end);
      const len = deflateSync(seg, before.length ? { level: 6, memLevel: 9, dictionary: before } : { level: 6, memLevel: 9 }).length;
      if (len < bestLen) {
        bestLen = len;
        bestPlan = plans[p];
      }
    }
    out.set(bestPlan.subarray(at0, end), at0);
  }
  return out;
}
