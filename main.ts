import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync } from 'node:zlib';
import {
  analyse,
  bandBruteFilter,
  bruteHystFilter,
  decodePng,
  filterImage,
  ihdrOf,
  paletteForm,
  pngOf,
  recombinePlans,
  samplesOf,
  transparentKey,
  wrapZlib,
} from './png.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const wasmBytes = readFileSync(new URL('./deflate.wasm', import.meta.url));
const { instance } = await WebAssembly.instantiate(wasmBytes);
const wasm = instance.exports;
const mem = new Uint8Array(wasm.memory.buffer);
const inPtr = wasm.get_in_ptr();
const outPtr = wasm.get_out_ptr();

function wasmDeflate(raw, stride, bpp, iters, maxChain) {
  mem.set(raw, inPtr);
  const outLen = wasm.deflate_optimal(raw.length, stride + 1, bpp, iters, maxChain);
  if (outLen <= 0) throw new Error('wasm deflate_optimal failed');
  return wrapZlib(mem.subarray(outPtr, outPtr + outLen), raw);
}

function buildForms(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum']],
      ['spatial', [0, 'minsum']],
    ]) {
      const p = paletteForm(rgba, width, height, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: bpp <= 2
      ? [0, 1, 2, 4, 'minsum', 'pairs', 'band8', 'band16', 'brute8']
      : [0, 1, 2, 4, 'minsum', 'pairs', 'band8', 'band16'],
  });
  return forms;
}

const SCREEN_OPTS = { level: 5, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

for (const id of readdirSync(I).sort()) {
  const rawBytes = new Uint8Array(readFileSync(join(I, id, 'image.png')));
  const { width, height, rgba } = decodePng(rawBytes);
  const forms = buildForms(rgba, width, height);

  const candidates = [];
  for (const form of forms) {
    const chunkOverhead = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    for (const choice of form.filters) {
      let data;
      if (typeof choice === 'string' && choice.startsWith('band')) {
        data = bandBruteFilter(form.samples, width, height, form.bpp, Number(choice.slice(4)), 5);
      } else if (choice === 'brute8') {
        data = bruteHystFilter(form.samples, width, height, form.bpp, 8);
      } else {
        data = filterImage(form.samples, width, height, form.bpp, choice);
      }
      const z = deflateSync(data, SCREEN_OPTS);
      candidates.push({
        form,
        choice,
        data,
        zlib: new Uint8Array(z.buffer, z.byteOffset, z.length),
        totalBytes: z.length + chunkOverhead,
      });
    }
  }

  candidates.sort((a, b) => a.totalBytes - b.totalBytes);
  let best = candidates[0];

  // Recombine top 3 plans of the winning form (8-row bands)
  const sameForm = candidates.filter((c) => c.form === best.form).slice(0, 3);
  if (sameForm.length >= 2 && best.form.colourType !== 3) {
    const recomb = recombinePlans(
      sameForm.map((c) => c.data),
      width,
      height,
      best.form.bpp,
      8
    );
    const rz = deflateSync(recomb, SCREEN_OPTS);
    const chunkOverhead = (best.form.plte ? 12 + best.form.plte.length : 0) + (best.form.trns ? 12 + best.form.trns.length : 0);
    if (rz.length + chunkOverhead < best.totalBytes) {
      best = {
        form: best.form,
        choice: 'recomb',
        data: recomb,
        zlib: new Uint8Array(rz.buffer, rz.byteOffset, rz.length),
        totalBytes: rz.length + chunkOverhead,
      };
    }
  }

  const c = best;
  const chunkOverhead = (c.form.plte ? 12 + c.form.plte.length : 0) + (c.form.trns ? 12 + c.form.trns.length : 0);
  const isLarge = c.data.length > 1500000;
  const optZlib = wasmDeflate(c.data, width * c.form.bpp, c.form.bpp, 11, isLarge ? 24 : 40);
  if (optZlib.length + chunkOverhead < best.totalBytes) {
    best = { form: c.form, zlib: optZlib, totalBytes: optZlib.length + chunkOverhead };
  }

  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);

  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOf(chunks));
}
