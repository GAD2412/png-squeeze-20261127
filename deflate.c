#include <stdint.h>
#include <stddef.h>

#define MAX_INPUT (3700000)
#define MAX_OUTPUT (3700000)
#define WINDOW_SIZE 32768
#define WINDOW_MASK (WINDOW_SIZE - 1)
#define HASH_BITS 16
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define MAX_MATCH 258
#define MIN_MATCH 3
#define POOL_CAP (22000000)

// Global buffers
static uint8_t g_in[MAX_INPUT];
static uint8_t g_out[MAX_OUTPUT];
static uint8_t g_samples[MAX_INPUT];

// Match finder tables: HC3 + BT4
static int32_t g_head3[HASH_SIZE];
static int32_t g_prev3[WINDOW_SIZE];
static int32_t g_head4[HASH_SIZE];
static int32_t g_son[WINDOW_SIZE * 2];
static uint16_t g_run_len[MAX_INPUT];

// Precomputed matches per position: (len - 3) | ((dist - 1) << 8)
static uint32_t g_pos_off[MAX_INPUT + 1];
static uint32_t g_pool[POOL_CAP];

// DP arrays
static uint32_t g_dp_cost[MAX_INPUT + 1];
static uint16_t g_dp_len[MAX_INPUT + 1];
static uint16_t g_dp_dist[MAX_INPUT + 1];

// Token stream
static uint16_t g_tok_val[MAX_INPUT];
static uint16_t g_tok_dist[MAX_INPUT];
static uint32_t g_tok_byte_pos[MAX_INPUT + 1];
static uint16_t g_best_tok_val[MAX_INPUT];
static uint16_t g_best_tok_dist[MAX_INPUT];
static uint32_t g_best_tok_byte_pos[MAX_INPUT + 1];
static uint16_t g_blk_val[MAX_INPUT];
static uint16_t g_blk_dist[MAX_INPUT];

// Bit-cost tables (in 1/256 bits)
static uint32_t g_lit_cost[286];
static uint32_t g_len_cost[259];
static uint32_t g_dist_cost[30];

uint8_t* get_in_ptr(void) { return g_in; }
uint8_t* get_out_ptr(void) { return g_out; }
uint8_t* get_samples_ptr(void) { return g_samples; }

static const uint16_t LEN_BASE[29] = {
  3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
};
static const uint8_t LEN_EXTRA[29] = {
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
};
static const uint16_t DIST_BASE[30] = {
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577
};
static const uint8_t DIST_EXTRA[30] = {
  0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
};
static const uint8_t CL_ORDER[19] = {
  16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15
};

static uint8_t g_len_sym[259];
static uint8_t g_dist_sym_lo[256];
static uint8_t g_dist_sym_hi[256];

static void init_tables(void) {
  static int initialized = 0;
  if (initialized) return;
  initialized = 1;
  for (int i = 0; i < 29; i++) {
    int base = LEN_BASE[i];
    int next = (i == 28) ? 259 : LEN_BASE[i + 1];
    for (int l = base; l < next; l++) g_len_sym[l] = (uint8_t)i;
  }
  for (int d = 1; d <= 256; d++) {
    int s = 0;
    while (s < 29 && DIST_BASE[s + 1] <= d) s++;
    g_dist_sym_lo[d - 1] = (uint8_t)s;
  }
  for (int d = 257; d <= 32768; d++) {
    int hi = (d - 1) >> 7;
    int s = 16;
    while (s < 29 && DIST_BASE[s + 1] <= d) s++;
    g_dist_sym_hi[hi] = (uint8_t)s;
  }
}

static inline uint32_t get_dist_sym(uint32_t d) {
  if (d <= 256) return g_dist_sym_lo[d - 1];
  return g_dist_sym_hi[(d - 1) >> 7];
}

// ============================================================================
// Length-Limited Huffman (Boundary Package-Merge)
// ============================================================================
typedef struct {
  uint32_t weight;
  int16_t sym;
  int32_t tail;
} BPMNode;

static BPMNode g_bpm_pool[288 * 16 * 2];
static int32_t g_bpm_len;

static void build_huffman_lengths(const uint32_t* freqs, int n_syms, int max_bits, uint8_t* lengths) {
  for (int i = 0; i < n_syms; i++) lengths[i] = 0;

  int active[288];
  int n_active = 0;
  for (int i = 0; i < n_syms; i++) {
    if (freqs[i] > 0) active[n_active++] = i;
  }
  if (n_active == 0) return;
  if (n_active == 1) { lengths[active[0]] = 1; return; }
  if (n_active == 2) { lengths[active[0]] = 1; lengths[active[1]] = 1; return; }

  for (int i = 1; i < n_active; i++) {
    int key = active[i];
    uint32_t kf = freqs[key];
    int j = i - 1;
    while (j >= 0 && (freqs[active[j]] > kf || (freqs[active[j]] == kf && active[j] > key))) {
      active[j + 1] = active[j];
      j--;
    }
    active[j + 1] = key;
  }

  int32_t lists[16][576];
  int list_len[16];
  g_bpm_len = 0;

  for (int b = 0; b < max_bits; b++) {
    int prev_len = (b == 0) ? 0 : list_len[b - 1];
    int n_pairs = prev_len >> 1;
    int i_leaf = 0;
    int i_pair = 0;
    int cur_len = 0;

    while (i_leaf < n_active || i_pair < n_pairs) {
      uint32_t w_leaf = (i_leaf < n_active) ? freqs[active[i_leaf]] : 0xFFFFFFFFu;
      uint32_t w_pair = 0xFFFFFFFFu;
      if (i_pair < n_pairs) {
        int32_t a = lists[b - 1][i_pair * 2];
        int32_t c = lists[b - 1][i_pair * 2 + 1];
        w_pair = g_bpm_pool[a].weight + g_bpm_pool[c].weight;
      }
      int32_t idx = g_bpm_len++;
      if (w_leaf <= w_pair) {
        g_bpm_pool[idx].weight = w_leaf;
        g_bpm_pool[idx].sym = (int16_t)active[i_leaf];
        g_bpm_pool[idx].tail = -1;
        i_leaf++;
      } else {
        int32_t a = lists[b - 1][i_pair * 2];
        int32_t c = lists[b - 1][i_pair * 2 + 1];
        g_bpm_pool[idx].weight = w_pair;
        g_bpm_pool[idx].sym = -1;
        g_bpm_pool[idx].tail = (a << 16) | (c & 0xFFFF);
        i_pair++;
      }
      lists[b][cur_len++] = idx;
    }
    list_len[b] = cur_len;
  }

  int take = 2 * n_active - 2;
  if (take > list_len[max_bits - 1]) take = list_len[max_bits - 1];

  int32_t stack[1024];
  int sp = 0;
  for (int i = 0; i < take; i++) stack[sp++] = lists[max_bits - 1][i];
  while (sp > 0) {
    int32_t idx = stack[--sp];
    if (g_bpm_pool[idx].sym >= 0) {
      lengths[g_bpm_pool[idx].sym]++;
    } else {
      stack[sp++] = g_bpm_pool[idx].tail >> 16;
      stack[sp++] = g_bpm_pool[idx].tail & 0xFFFF;
    }
  }
}

static void build_huffman_codes(const uint8_t* lengths, int n_syms, uint16_t* codes) {
  uint16_t bl_count[16] = {0};
  for (int i = 0; i < n_syms; i++) {
    if (lengths[i] > 0) bl_count[lengths[i]]++;
  }
  uint16_t next_code[16] = {0};
  uint16_t code = 0;
  for (int bits = 1; bits <= 15; bits++) {
    code = (code + bl_count[bits - 1]) << 1;
    next_code[bits] = code;
  }
  for (int i = 0; i < n_syms; i++) {
    int len = lengths[i];
    if (len == 0) { codes[i] = 0; continue; }
    uint16_t c = next_code[len]++;
    uint16_t rev = 0;
    for (int b = 0; b < len; b++) {
      rev = (rev << 1) | (c & 1);
      c >>= 1;
    }
    codes[i] = rev;
  }
}

// ============================================================================
// Bitstream Writer
// ============================================================================
typedef struct {
  uint8_t* buf;
  uint32_t byte_pos;
  uint64_t bit_buf;
  int bit_cnt;
} BitWriter;

static inline void bw_init(BitWriter* bw, uint8_t* buf) {
  bw->buf = buf;
  bw->byte_pos = 0;
  bw->bit_buf = 0;
  bw->bit_cnt = 0;
}

static inline void bw_write(BitWriter* bw, uint32_t val, int nbits) {
  bw->bit_buf |= ((uint64_t)val) << bw->bit_cnt;
  bw->bit_cnt += nbits;
  while (bw->bit_cnt >= 8) {
    bw->buf[bw->byte_pos++] = (uint8_t)(bw->bit_buf & 0xFF);
    bw->bit_buf >>= 8;
    bw->bit_cnt -= 8;
  }
}

static inline void bw_flush(BitWriter* bw) {
  if (bw->bit_cnt > 0) {
    bw->buf[bw->byte_pos++] = (uint8_t)(bw->bit_buf & 0xFF);
    bw->bit_buf = 0;
    bw->bit_cnt = 0;
  }
}

// ============================================================================
// Dynamic Huffman Header & RLE Encoder
// ============================================================================
static int encode_cl_rle(const uint8_t* ll_len, int hlit_cnt, const uint8_t* d_len, int hdist_cnt,
                         uint8_t* rle_syms, uint8_t* rle_extra) {
  uint8_t all[320];
  for (int i = 0; i < hlit_cnt; i++) all[i] = ll_len[i];
  for (int i = 0; i < hdist_cnt; i++) all[hlit_cnt + i] = d_len[i];
  int total = hlit_cnt + hdist_cnt;

  int n = 0;
  int i = 0;
  while (i < total) {
    uint8_t v = all[i];
    int run = 1;
    while (i + run < total && all[i + run] == v) run++;
    if (v == 0) {
      while (run >= 11) {
        int take = run > 138 ? 138 : run;
        rle_syms[n] = 18;
        rle_extra[n++] = (uint8_t)(take - 11);
        run -= take;
        i += take;
      }
      if (run >= 3) {
        rle_syms[n] = 17;
        rle_extra[n++] = (uint8_t)(run - 3);
        i += run;
      } else {
        while (run-- > 0) {
          rle_syms[n] = 0;
          rle_extra[n++] = 0;
          i++;
        }
      }
    } else {
      rle_syms[n] = v;
      rle_extra[n++] = 0;
      i++;
      run--;
      while (run >= 3) {
        int take = run > 6 ? 6 : run;
        rle_syms[n] = 16;
        rle_extra[n++] = (uint8_t)(take - 3);
        run -= take;
        i += take;
      }
      while (run-- > 0) {
        rle_syms[n] = v;
        rle_extra[n++] = 0;
        i++;
      }
    }
  }
  return n;
}

static uint32_t measure_block_bits(const uint16_t* tok_val, const uint16_t* tok_dist, int start, int end,
                                   uint8_t* ll_len_out, uint8_t* d_len_out) {
  uint32_t ll_freq[286] = {0};
  uint32_t d_freq[30] = {0};
  for (int i = start; i < end; i++) {
    if (tok_dist[i] == 0) ll_freq[tok_val[i]]++;
    else {
      ll_freq[257 + g_len_sym[tok_val[i]]]++;
      d_freq[get_dist_sym(tok_dist[i])]++;
    }
  }
  ll_freq[256] = 1;

  uint8_t ll_len[286];
  uint8_t d_len[30];
  build_huffman_lengths(ll_freq, 286, 15, ll_len);
  build_huffman_lengths(d_freq, 30, 15, d_len);

  if (ll_len_out) for (int i = 0; i < 286; i++) ll_len_out[i] = ll_len[i];
  if (d_len_out) for (int i = 0; i < 30; i++) d_len_out[i] = d_len[i];

  int hlit_cnt = 286;
  while (hlit_cnt > 257 && ll_len[hlit_cnt - 1] == 0) hlit_cnt--;
  int hdist_cnt = 30;
  while (hdist_cnt > 1 && d_len[hdist_cnt - 1] == 0) hdist_cnt--;

  uint8_t rle_syms[320];
  uint8_t rle_extra[320];
  int n_rle = encode_cl_rle(ll_len, hlit_cnt, d_len, hdist_cnt, rle_syms, rle_extra);

  uint32_t cl_freq[19] = {0};
  for (int i = 0; i < n_rle; i++) cl_freq[rle_syms[i]]++;
  uint8_t cl_len[19];
  build_huffman_lengths(cl_freq, 19, 7, cl_len);

  int hclen_cnt = 19;
  while (hclen_cnt > 4 && cl_len[CL_ORDER[hclen_cnt - 1]] == 0) hclen_cnt--;

  uint32_t bits = 3 + 5 + 5 + 4 + (uint32_t)hclen_cnt * 3;
  for (int i = 0; i < n_rle; i++) {
    uint8_t s = rle_syms[i];
    bits += cl_len[s];
    if (s == 16) bits += 2;
    else if (s == 17) bits += 3;
    else if (s == 18) bits += 7;
  }

  for (int i = 0; i < 286; i++) {
    if (ll_freq[i] > 0) {
      bits += ll_freq[i] * ll_len[i];
      if (i >= 257) bits += ll_freq[i] * LEN_EXTRA[i - 257];
    }
  }
  for (int i = 0; i < 30; i++) {
    if (d_freq[i] > 0) bits += d_freq[i] * (d_len[i] + DIST_EXTRA[i]);
  }
  return bits;
}

static void write_dynamic_block(BitWriter* bw, const uint16_t* tok_val, const uint16_t* tok_dist,
                                int start, int end, int is_final) {
  uint32_t ll_freq[286] = {0};
  uint32_t d_freq[30] = {0};
  for (int i = start; i < end; i++) {
    if (tok_dist[i] == 0) ll_freq[tok_val[i]]++;
    else {
      ll_freq[257 + g_len_sym[tok_val[i]]]++;
      d_freq[get_dist_sym(tok_dist[i])]++;
    }
  }
  ll_freq[256] = 1;

  uint8_t ll_len[286];
  uint8_t d_len[30];
  build_huffman_lengths(ll_freq, 286, 15, ll_len);
  build_huffman_lengths(d_freq, 30, 15, d_len);

  uint16_t ll_code[286];
  uint16_t d_code[30];
  build_huffman_codes(ll_len, 286, ll_code);
  build_huffman_codes(d_len, 30, d_code);

  int hlit_cnt = 286;
  while (hlit_cnt > 257 && ll_len[hlit_cnt - 1] == 0) hlit_cnt--;
  int hdist_cnt = 30;
  while (hdist_cnt > 1 && d_len[hdist_cnt - 1] == 0) hdist_cnt--;

  uint8_t rle_syms[320];
  uint8_t rle_extra[320];
  int n_rle = encode_cl_rle(ll_len, hlit_cnt, d_len, hdist_cnt, rle_syms, rle_extra);

  uint32_t cl_freq[19] = {0};
  for (int i = 0; i < n_rle; i++) cl_freq[rle_syms[i]]++;
  uint8_t cl_len[19];
  uint16_t cl_code[19];
  build_huffman_lengths(cl_freq, 19, 7, cl_len);
  build_huffman_codes(cl_len, 19, cl_code);

  int hclen_cnt = 19;
  while (hclen_cnt > 4 && cl_len[CL_ORDER[hclen_cnt - 1]] == 0) hclen_cnt--;

  bw_write(bw, is_final ? 1 : 0, 1);
  bw_write(bw, 2, 2);
  bw_write(bw, (uint32_t)(hlit_cnt - 257), 5);
  bw_write(bw, (uint32_t)(hdist_cnt - 1), 5);
  bw_write(bw, (uint32_t)(hclen_cnt - 4), 4);
  for (int i = 0; i < hclen_cnt; i++) bw_write(bw, cl_len[CL_ORDER[i]], 3);
  for (int i = 0; i < n_rle; i++) {
    uint8_t s = rle_syms[i];
    bw_write(bw, cl_code[s], cl_len[s]);
    if (s == 16) bw_write(bw, rle_extra[i], 2);
    else if (s == 17) bw_write(bw, rle_extra[i], 3);
    else if (s == 18) bw_write(bw, rle_extra[i], 7);
  }

  for (int i = start; i < end; i++) {
    if (tok_dist[i] == 0) {
      uint16_t sym = tok_val[i];
      bw_write(bw, ll_code[sym], ll_len[sym]);
    } else {
      uint16_t len = tok_val[i];
      uint16_t dist = tok_dist[i];
      uint8_t lsym = g_len_sym[len];
      uint16_t ll_s = 257 + lsym;
      bw_write(bw, ll_code[ll_s], ll_len[ll_s]);
      if (LEN_EXTRA[lsym] > 0) bw_write(bw, (uint32_t)(len - LEN_BASE[lsym]), LEN_EXTRA[lsym]);
      uint32_t dsym = get_dist_sym(dist);
      bw_write(bw, d_code[dsym], d_len[dsym]);
      if (DIST_EXTRA[dsym] > 0) bw_write(bw, (uint32_t)(dist - DIST_BASE[dsym]), DIST_EXTRA[dsym]);
    }
  }
  bw_write(bw, ll_code[256], ll_len[256]);
}

// ============================================================================
// Single-Pass Match Finder: BT4 + HC3 + 2D Strides -> Match Pool
// ============================================================================
static inline uint32_t hash3(const uint8_t* p) {
  return ((uint32_t)p[0] ^ ((uint32_t)p[1] << 5) ^ ((uint32_t)p[2] << 10)) & HASH_MASK;
}

static inline uint32_t hash4(const uint8_t* p) {
  uint32_t v = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
  return (v * 2654435761u) >> (32 - HASH_BITS);
}

static void precompute_matches(int n, int stride, int bpp, int bt_depth) {
  g_run_len[n - 1] = 1;
  for (int i = n - 2; i >= 0; i--) {
    if (g_in[i] == g_in[i + 1]) {
      uint16_t r = g_run_len[i + 1] + 1;
      g_run_len[i] = r > MAX_MATCH ? MAX_MATCH : r;
    } else {
      g_run_len[i] = 1;
    }
  }

  for (int i = 0; i < HASH_SIZE; i++) {
    g_head3[i] = -1;
    g_head4[i] = -1;
  }

  int probes[8];
  int n_probes = 0;
  probes[n_probes++] = 1;
  if (bpp > 1) probes[n_probes++] = bpp;
  if (stride > 0 && stride <= WINDOW_SIZE) {
    probes[n_probes++] = stride;
    if (stride - bpp >= 1) probes[n_probes++] = stride - bpp;
    if (stride + bpp <= WINDOW_SIZE) probes[n_probes++] = stride + bpp;
    if (2 * stride <= WINDOW_SIZE) probes[n_probes++] = 2 * stride;
    if (3 * stride <= WINDOW_SIZE) probes[n_probes++] = 3 * stride;
    if (4 * stride <= WINDOW_SIZE) probes[n_probes++] = 4 * stride;
  }

  uint32_t pool_pos = 0;
  uint16_t best_d[259];

  for (int pos = 0; pos < n; pos++) {
    g_pos_off[pos] = pool_pos;
    int avail = n - pos;
    if (avail < MIN_MATCH) continue;
    int max_l = avail < MAX_MATCH ? avail : MAX_MATCH;

    // Fast-path for 258-byte flat streaks (skip BT4 and HC3 in middle of long flat run)
    if (g_run_len[pos] >= MAX_MATCH && pos > 0 && g_in[pos - 1] == g_in[pos]) {
      if (pool_pos < POOL_CAP) {
        g_pool[pool_pos++] = (uint32_t)(MAX_MATCH - 3); // len=258, dist=1
      }
      g_son[2 * (pos & WINDOW_MASK)] = -1;
      g_son[2 * (pos & WINDOW_MASK) + 1] = -1;
      continue;
    }

    int limit = pos - WINDOW_SIZE + 1;
    if (limit < 0) limit = 0;

    int best_len = 2;
    for (int l = 3; l <= max_l; l++) best_d[l] = 0xFFFF;

    // 1) Probe 2D stride distances
    for (int p = 0; p < n_probes; p++) {
      int d = probes[p];
      if (d <= pos && d <= WINDOW_SIZE) {
        const uint8_t* ref = g_in + pos - d;
        if (ref[0] == g_in[pos] && ref[1] == g_in[pos + 1] && ref[2] == g_in[pos + 2]) {
          int l = 3;
          while (l < max_l && ref[l] == g_in[pos + l]) l++;
          for (int k = 3; k <= l; k++) {
            if ((uint16_t)d < best_d[k]) best_d[k] = (uint16_t)d;
          }
          if (l > best_len) best_len = l;
        }
      }
    }

    // 2) HC3 (chain of 24 on small, 8 on large)
    uint32_t h3 = hash3(g_in + pos);
    int cur3 = g_head3[h3];
    g_prev3[pos & WINDOW_MASK] = cur3;
    g_head3[h3] = pos;
    int c3 = n > 1500000 ? 8 : 24;
    while (cur3 >= limit && c3-- > 0) {
      int d = pos - cur3;
      const uint8_t* ref = g_in + cur3;
      if (ref[0] == g_in[pos] && ref[1] == g_in[pos + 1] && ref[2] == g_in[pos + 2]) {
        int l = 3;
        while (l < max_l && ref[l] == g_in[pos + l]) l++;
        for (int k = 3; k <= l; k++) {
          if ((uint16_t)d < best_d[k]) best_d[k] = (uint16_t)d;
        }
        if (l > best_len) best_len = l;
      }
      int nxt = g_prev3[cur3 & WINDOW_MASK];
      if (nxt >= cur3) break;
      cur3 = nxt;
    }

    // 3) BT4 Binary Tree Search + Insert
    if (avail >= 4) {
      uint32_t h4 = hash4(g_in + pos);
      int cur = g_head4[h4];
      g_head4[h4] = pos;

      int32_t* ptr0 = &g_son[2 * (pos & WINDOW_MASK) + 1]; // right (larger)
      int32_t* ptr1 = &g_son[2 * (pos & WINDOW_MASK)];     // left (smaller)
      int len0 = 0;
      int len1 = 0;
      int depth = bt_depth;

      for (;;) {
        if (cur < limit || depth-- == 0) {
          *ptr0 = -1;
          *ptr1 = -1;
          break;
        }
        int d = pos - cur;
        const uint8_t* ref = g_in + cur;
        int len = len0 < len1 ? len0 : len1;
        if (len < 4) len = 0;
        while (len < max_l && ref[len] == g_in[pos + len]) len++;

        if (len >= 4) {
          for (int k = 4; k <= len; k++) {
            if ((uint16_t)d < best_d[k]) best_d[k] = (uint16_t)d;
          }
          if (len > best_len) best_len = len;
        }

        if (len == max_l) {
          *ptr1 = g_son[2 * (cur & WINDOW_MASK)];
          *ptr0 = g_son[2 * (cur & WINDOW_MASK) + 1];
          break;
        }
        if (ref[len] < g_in[pos + len]) {
          *ptr1 = cur;
          ptr1 = &g_son[2 * (cur & WINDOW_MASK) + 1];
          cur = *ptr1;
          len1 = len;
        } else {
          *ptr0 = cur;
          ptr0 = &g_son[2 * (cur & WINDOW_MASK)];
          cur = *ptr0;
          len0 = len;
        }
      }
    }

    // Store strictly Pareto-optimal (len, dist) pairs
    if (best_len >= 3) {
      if ((POOL_CAP - pool_pos) > 48) {
        uint16_t min_d = 0xFFFF;
        uint32_t tmp[64];
        int nt = 0;
        for (int l = best_len; l >= 3; l--) {
          uint16_t d = best_d[l];
          if (d < min_d) {
            min_d = d;
            if (nt < 64) tmp[nt++] = (uint32_t)(l - 3) | ((uint32_t)(d - 1) << 8);
          }
        }
        for (int i = nt - 1; i >= 0; i--) {
          g_pool[pool_pos++] = tmp[i];
        }
      } else if (pool_pos < POOL_CAP) {
        g_pool[pool_pos++] = (uint32_t)(best_len - 3) | ((uint32_t)(best_d[best_len] - 1) << 8);
      }
    }
  }
  g_pos_off[n] = pool_pos;
}

// ============================================================================
// DP Optimal Parser over Precomputed Matches (Range [start_pos, end_pos))
// ============================================================================
static void init_fixed_costs(void) {
  for (int i = 0; i <= 143; i++) g_lit_cost[i] = 8 << 8;
  for (int i = 144; i <= 255; i++) g_lit_cost[i] = 9 << 8;
  g_lit_cost[256] = 7 << 8;
  for (int i = 257; i <= 279; i++) g_lit_cost[i] = 7 << 8;
  for (int i = 280; i <= 285; i++) g_lit_cost[i] = 8 << 8;
  for (int l = 3; l <= 258; l++) {
    uint8_t ls = g_len_sym[l];
    g_len_cost[l] = g_lit_cost[257 + ls] + ((uint32_t)LEN_EXTRA[ls] << 8);
  }
  for (int d = 0; d < 30; d++) {
    g_dist_cost[d] = (5 + (uint32_t)DIST_EXTRA[d]) << 8;
  }
}

// Fast deterministic log2(x) in 1/256 fixed-point (for x >= 1)
static uint32_t log2_fp8(uint32_t x) {
  if (x <= 1) return 0;
  int msb = 31 - __builtin_clz(x);
  // Fractional part from next 4 bits: log2(1 + f) ~ f - 0.5*f^2, table of 16 values
  static const uint8_t frac_lut[16] = {
    0, 22, 43, 64, 83, 101, 118, 134, 150, 165, 179, 193, 206, 219, 232, 244
  };
  uint32_t frac = (msb >= 4) ? ((x >> (msb - 4)) & 15u) : ((x << (4 - msb)) & 15u);
  return ((uint32_t)msb << 8) + frac_lut[frac];
}

static void update_costs_fractional(const uint16_t* tok_val, const uint16_t* tok_dist, int start, int end) {
  uint32_t ll_f[286] = {0};
  uint32_t d_f[30] = {0};
  uint32_t ll_tot = 1;
  uint32_t d_tot = 0;
  for (int i = start; i < end; i++) {
    if (tok_dist[i] == 0) {
      ll_f[tok_val[i]]++;
      ll_tot++;
    } else {
      ll_f[257 + g_len_sym[tok_val[i]]]++;
      ll_tot++;
      d_f[get_dist_sym(tok_dist[i])]++;
      d_tot++;
    }
  }
  ll_f[256] = 1;
  uint32_t log_ll_tot = log2_fp8((ll_tot << 1) + 286);
  for (int i = 0; i < 286; i++) {
    uint32_t num = (ll_f[i] << 1) + 1;
    uint32_t c = log_ll_tot - log2_fp8(num);
    if (c > (15u << 8)) c = (15u << 8);
    if (c < (1u << 8)) c = (1u << 8);
    g_lit_cost[i] = c;
  }
  for (int l = 3; l <= 258; l++) {
    uint8_t ls = g_len_sym[l];
    g_len_cost[l] = g_lit_cost[257 + ls] + ((uint32_t)LEN_EXTRA[ls] << 8);
  }
  uint32_t log_d_tot = log2_fp8((d_tot << 1) + 30);
  for (int d = 0; d < 30; d++) {
    uint32_t num = (d_f[d] << 1) + 1;
    uint32_t c = log_d_tot - log2_fp8(num);
    if (c > (15u << 8)) c = (15u << 8);
    if (c < (1u << 8)) c = (1u << 8);
    g_dist_cost[d] = c + ((uint32_t)DIST_EXTRA[d] << 8);
  }
}

static void update_costs_from_lengths(const uint8_t* ll_len, const uint8_t* d_len) {
  for (int i = 0; i < 286; i++) {
    g_lit_cost[i] = (ll_len[i] > 0 ? (uint32_t)ll_len[i] : 10u) << 8;
  }
  for (int l = 3; l <= 258; l++) {
    uint8_t ls = g_len_sym[l];
    g_len_cost[l] = g_lit_cost[257 + ls] + ((uint32_t)LEN_EXTRA[ls] << 8);
  }
  for (int d = 0; d < 30; d++) {
    g_dist_cost[d] = ((d_len[d] > 0 ? (uint32_t)d_len[d] : 10u) + (uint32_t)DIST_EXTRA[d]) << 8;
  }
}

static int run_dp_range(int start_pos, int end_pos, int tok_offset) {
  for (int i = start_pos; i <= end_pos; i++) g_dp_cost[i] = 0xFFFFFFFFu;
  g_dp_cost[start_pos] = 0;

  for (int pos = start_pos; pos < end_pos; pos++) {
    uint32_t c_here = g_dp_cost[pos];
    uint32_t c_lit = c_here + g_lit_cost[g_in[pos]];
    if (c_lit < g_dp_cost[pos + 1]) {
      g_dp_cost[pos + 1] = c_lit;
      g_dp_len[pos + 1] = 1;
      g_dp_dist[pos + 1] = 0;
    }

    uint32_t m_start = g_pos_off[pos];
    uint32_t m_end = g_pos_off[pos + 1];
    int avail = end_pos - pos;
    int max_seen = 2;
    for (uint32_t m = m_start; m < m_end; m++) {
      uint32_t entry = g_pool[m];
      int l = (int)(entry & 0xFF) + 3;
      uint16_t d = (uint16_t)((entry >> 8) + 1);
      if (l > avail) l = avail;
      if (l < 3) continue;
      uint32_t dc = g_dist_cost[get_dist_sym(d)];
      int l_end = l;
      // Fast-path for 258-byte d=1 flat streaks: only relax 258 (and 3..4 if needed)
      if (m_end - m_start == 1 && l == MAX_MATCH && d == 1) {
        uint32_t c_m = c_here + g_len_cost[MAX_MATCH] + dc;
        if (c_m < g_dp_cost[pos + MAX_MATCH]) {
          g_dp_cost[pos + MAX_MATCH] = c_m;
          g_dp_len[pos + MAX_MATCH] = MAX_MATCH;
          g_dp_dist[pos + MAX_MATCH] = 1;
        }
        continue;
      }
      int short_end = (l == MAX_MATCH && d <= 4) ? 16 : (l < 48 ? l : 48);
      for (int k = max_seen + 1; k <= short_end; k++) {
        uint32_t c_m = c_here + g_len_cost[k] + dc;
        if (c_m < g_dp_cost[pos + k]) {
          g_dp_cost[pos + k] = c_m;
          g_dp_len[pos + k] = (uint16_t)k;
          g_dp_dist[pos + k] = d;
        }
      }
      if (short_end > max_seen) max_seen = short_end;
      if (l_end > max_seen) {
        uint32_t c_m = c_here + g_len_cost[l_end] + dc;
        if (c_m < g_dp_cost[pos + l_end]) {
          g_dp_cost[pos + l_end] = c_m;
          g_dp_len[pos + l_end] = (uint16_t)l_end;
          g_dp_dist[pos + l_end] = d;
        }
        max_seen = l_end;
      }
    }
  }

  // Traceback
  int n_tok = 0;
  int p = end_pos;
  while (p > start_pos) {
    uint16_t l = g_dp_len[p];
    uint16_t d = g_dp_dist[p];
    if (d == 0) {
      g_tok_val[tok_offset + n_tok] = g_in[p - 1];
      g_tok_dist[tok_offset + n_tok] = 0;
      g_tok_byte_pos[tok_offset + n_tok] = (uint32_t)(p - 1);
      n_tok++;
      p -= 1;
    } else {
      g_tok_val[tok_offset + n_tok] = l;
      g_tok_dist[tok_offset + n_tok] = d;
      g_tok_byte_pos[tok_offset + n_tok] = (uint32_t)(p - l);
      n_tok++;
      p -= l;
    }
  }
  for (int i = 0, j = n_tok - 1; i < j; i++, j--) {
    uint16_t tv = g_tok_val[tok_offset + i]; g_tok_val[tok_offset + i] = g_tok_val[tok_offset + j]; g_tok_val[tok_offset + j] = tv;
    uint16_t td = g_tok_dist[tok_offset + i]; g_tok_dist[tok_offset + i] = g_tok_dist[tok_offset + j]; g_tok_dist[tok_offset + j] = td;
    uint32_t tp = g_tok_byte_pos[tok_offset + i]; g_tok_byte_pos[tok_offset + i] = g_tok_byte_pos[tok_offset + j]; g_tok_byte_pos[tok_offset + j] = tp;
  }
  g_tok_byte_pos[tok_offset + n_tok] = (uint32_t)end_pos;
  return n_tok;
}

// ============================================================================
// Block Splitting + Per-Block Refinement
// ============================================================================
#define MAX_BLOCKS 64

static int split_blocks(const uint16_t* tok_val, const uint16_t* tok_dist, int n_tok, int* splits) {
  int n_blocks = 1;
  splits[0] = 0;
  splits[1] = n_tok;
  if (n_tok < 512) return 1;

  for (int iter = 0; iter < 36 && n_blocks < MAX_BLOCKS; iter++) {
    int best_b = -1;
    int best_mid = -1;
    int32_t best_gain = 16;

    for (int b = 0; b < n_blocks; b++) {
      int s = splits[b];
      int e = splits[b + 1];
      if (e - s < 768) continue;
      uint32_t orig_bits = measure_block_bits(tok_val, tok_dist, s, e, NULL, NULL);
      int step = (e - s) / 16;
      if (step < 128) step = 128;
      for (int mid = s + step; mid <= e - step; mid += step) {
        uint32_t b1 = measure_block_bits(tok_val, tok_dist, s, mid, NULL, NULL);
        uint32_t b2 = measure_block_bits(tok_val, tok_dist, mid, e, NULL, NULL);
        int32_t gain = (int32_t)orig_bits - (int32_t)(b1 + b2);
        if (gain > best_gain) {
          best_gain = gain;
          best_b = b;
          best_mid = mid;
        }
      }
    }
    if (best_b < 0) break;
    // Refine best_mid locally
    int s = splits[best_b];
    int e = splits[best_b + 1];
    int orig_bits = (int)measure_block_bits(tok_val, tok_dist, s, e, NULL, NULL);
    for (int delta = 128; delta >= 32; delta >>= 1) {
      for (int dir = -1; dir <= 1; dir += 2) {
        int cand = best_mid + dir * delta;
        if (cand - s >= 256 && e - cand >= 256) {
          int32_t gain = orig_bits - (int32_t)(measure_block_bits(tok_val, tok_dist, s, cand, NULL, NULL) +
                                                measure_block_bits(tok_val, tok_dist, cand, e, NULL, NULL));
          if (gain > best_gain) {
            best_gain = gain;
            best_mid = cand;
          }
        }
      }
    }
    for (int k = n_blocks + 1; k > best_b + 1; k--) splits[k] = splits[k - 1];
    splits[best_b + 1] = best_mid;
    n_blocks++;
  }
  return n_blocks;
}

static int run_lazy_range(int start_pos, int end_pos) {
  int n_tok = 0;
  int pos = start_pos;
  while (pos < end_pos) {
    uint32_t m_start = g_pos_off[pos];
    uint32_t m_end = g_pos_off[pos + 1];
    if (m_start == m_end) {
      g_tok_val[n_tok] = g_in[pos];
      g_tok_dist[n_tok] = 0;
      g_tok_byte_pos[n_tok] = (uint32_t)pos;
      n_tok++;
      pos++;
      continue;
    }
    uint32_t e = g_pool[m_end - 1]; // longest match
    int l = (int)(e & 0xFF) + 3;
    uint16_t d = (uint16_t)((e >> 8) + 1);
    int avail = end_pos - pos;
    if (l > avail) l = avail;
    if (l < 3) {
      g_tok_val[n_tok] = g_in[pos];
      g_tok_dist[n_tok] = 0;
      g_tok_byte_pos[n_tok] = (uint32_t)pos;
      n_tok++;
      pos++;
      continue;
    }
    // Lazy check at pos + 1
    if (pos + 1 < end_pos && l < 128) {
      uint32_t ns = g_pos_off[pos + 1];
      uint32_t ne = g_pos_off[pos + 2];
      if (ne > ns) {
        int nl = (int)(g_pool[ne - 1] & 0xFF) + 3;
        if (nl > end_pos - (pos + 1)) nl = end_pos - (pos + 1);
        if (nl >= l + 2) {
          g_tok_val[n_tok] = g_in[pos];
          g_tok_dist[n_tok] = 0;
          g_tok_byte_pos[n_tok] = (uint32_t)pos;
          n_tok++;
          pos++;
          continue;
        }
      }
    }
    g_tok_val[n_tok] = (uint16_t)l;
    g_tok_dist[n_tok] = d;
    g_tok_byte_pos[n_tok] = (uint32_t)pos;
    n_tok++;
    pos += l;
  }
  g_tok_byte_pos[n_tok] = (uint32_t)end_pos;
  return n_tok;
}

int deflate_optimal(int len, int stride, int bpp, int iters, int bt_depth) {
  if (len <= 0 || len > MAX_INPUT) return -1;
  init_tables();
  precompute_matches(len, stride, bpp, bt_depth);

  // Fast lazy pass -> block split -> per-block Zopfli DP
  int lazy_tok = run_lazy_range(0, len);
  for (int i = 0; i < lazy_tok; i++) {
    g_best_tok_val[i] = g_tok_val[i];
    g_best_tok_dist[i] = g_tok_dist[i];
    g_best_tok_byte_pos[i] = g_tok_byte_pos[i];
  }
  g_best_tok_byte_pos[lazy_tok] = (uint32_t)len;

  int splits[MAX_BLOCKS + 1];
  int n_blocks = split_blocks(g_best_tok_val, g_best_tok_dist, lazy_tok, splits);

  uint8_t ll_len[286];
  uint8_t d_len[30];

  // Collect per-block optimized tokens so we can do an adjacent-block merge pass
  static uint16_t g_final_val[MAX_INPUT];
  static uint16_t g_final_dist[MAX_INPUT];
  int final_splits[MAX_BLOCKS + 1];
  int final_tok = 0;
  final_splits[0] = 0;

  for (int b = 0; b < n_blocks; b++) {
    int ts = splits[b];
    int te = splits[b + 1];
    int b_start = (int)g_best_tok_byte_pos[ts];
    int b_end = (int)g_best_tok_byte_pos[te];

    uint32_t blk_best_bits = measure_block_bits(g_best_tok_val, g_best_tok_dist, ts, te, ll_len, d_len);
    int use_refined = 0;
    int refined_cnt = 0;

    update_costs_fractional(g_best_tok_val, g_best_tok_dist, ts, te);
    int no_improve = 0;
    int did_huff = 0;
    for (int it = 0; it < iters; it++) {
      int cnt = run_dp_range(b_start, b_end, 0);
      uint32_t bits = measure_block_bits(g_tok_val, g_tok_dist, 0, cnt, ll_len, d_len);
      if (bits < blk_best_bits) {
        blk_best_bits = bits;
        refined_cnt = cnt;
        use_refined = 1;
        no_improve = 0;
        for (int k = 0; k < cnt; k++) {
          g_blk_val[k] = g_tok_val[k];
          g_blk_dist[k] = g_tok_dist[k];
        }
      } else {
        no_improve++;
        if (no_improve >= 2 && it >= 4) {
          if (!did_huff) {
            did_huff = 1;
            update_costs_from_lengths(ll_len, d_len);
            continue;
          }
          break;
        }
      }
      if (it < iters - 2 && !did_huff) update_costs_fractional(g_tok_val, g_tok_dist, 0, cnt);
      else update_costs_from_lengths(ll_len, d_len);
    }

    if (use_refined) {
      for (int k = 0; k < refined_cnt; k++) {
        g_final_val[final_tok + k] = g_blk_val[k];
        g_final_dist[final_tok + k] = g_blk_dist[k];
      }
      final_tok += refined_cnt;
    } else {
      int cnt = te - ts;
      for (int k = 0; k < cnt; k++) {
        g_final_val[final_tok + k] = g_best_tok_val[ts + k];
        g_final_dist[final_tok + k] = g_best_tok_dist[ts + k];
      }
      final_tok += cnt;
    }
    final_splits[b + 1] = final_tok;
  }

  // Adjacent-block merge pass: merge (b, b+1) if combined block is smaller
  int nb = n_blocks;
  int merged = 1;
  while (merged && nb > 1) {
    merged = 0;
    for (int b = 0; b < nb - 1; b++) {
      int s0 = final_splits[b], s1 = final_splits[b + 1], s2 = final_splits[b + 2];
      uint32_t b_sep = measure_block_bits(g_final_val, g_final_dist, s0, s1, NULL, NULL) +
                       measure_block_bits(g_final_val, g_final_dist, s1, s2, NULL, NULL);
      uint32_t b_comb = measure_block_bits(g_final_val, g_final_dist, s0, s2, NULL, NULL);
      if (b_comb <= b_sep) {
        for (int k = b + 1; k < nb; k++) final_splits[k] = final_splits[k + 1];
        nb--;
        merged = 1;
        break;
      }
    }
  }

  BitWriter bw;
  bw_init(&bw, g_out);
  for (int b = 0; b < nb; b++) {
    write_dynamic_block(&bw, g_final_val, g_final_dist, final_splits[b], final_splits[b + 1], b == nb - 1);
  }
  bw_flush(&bw);
  return (int)bw.byte_pos;
}
