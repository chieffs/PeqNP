/* For each valid 8-set S (lines of clause indices from nae5), find 3 blocks (var v, set of clause positions in S
   holding v) to move to fresh vars 5,6,7: blocks of one var pairwise disjoint, every var keeps an occurrence,
   and all 8 flip variants cover the 16 classes. Clause table as in nae5.c (same generation order).
   usage: naewit < list > witnesses   (output: S | v:mask v:mask v:mask, mask over positions 0..7 of S) */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static int nc, cv[64][3], cs[64][3], ck[64], flipT[64][5];
static uint16_t K[64];
static int canon_idx(int k, int *v, int *s) { /* sort by var, normalize first sign */
  int vv[3], ss[3];
  for (int a = 0; a < k; a++) { vv[a] = v[a]; ss[a] = s[a]; }
  for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (vv[b] < vv[a]) { int t = vv[a]; vv[a] = vv[b]; vv[b] = t; t = ss[a]; ss[a] = ss[b]; ss[b] = t; }
  int s0 = ss[0];
  for (int i = 0; i < nc; i++) {
    if (ck[i] != k) continue;
    int ok = 1;
    for (int a = 0; a < k; a++) if (cv[i][a] != vv[a] || cs[i][a] != (ss[a] ^ s0)) ok = 0;
    if (ok) return i;
  }
  return -1;
}
int main(void) {
  for (int k = 2; k <= 3; k++)
    for (int m = 0; m < 32; m++) {
      if (__builtin_popcount(m) != k) continue;
      int vs[3], t = 0;
      for (int v = 0; v < 5; v++) if (m >> v & 1) vs[t++] = v;
      for (int sg = 0; sg < (1 << (k - 1)); sg++) {
        ck[nc] = k;
        for (int u = 0; u < k; u++) { cv[nc][u] = vs[u]; cs[nc][u] = u == 0 ? 0 : (sg >> (u - 1)) & 1; }
        uint16_t km = 0;
        for (int a = 0; a < 16; a++) {
          int val0 = -1, eq = 1;
          for (int u = 0; u < k; u++) { int x = ((a >> cv[nc][u]) & 1) ^ cs[nc][u]; if (val0 < 0) val0 = x; else if (x != val0) eq = 0; }
          if (eq) km |= 1 << a;
        }
        K[nc++] = km;
      }
    }
  for (int i = 0; i < nc; i++)
    for (int v = 0; v < 5; v++) {
      flipT[i][v] = -1;
      int s2[3], has = 0;
      for (int a = 0; a < ck[i]; a++) { s2[a] = cs[i][a] ^ (cv[i][a] == v); has |= cv[i][a] == v; }
      if (has) flipT[i][v] = canon_idx(ck[i], cv[i], s2);
    }
  int S[8], nsets = 0, fails = 0;
  while (scanf("%d %d %d %d %d %d %d %d", &S[0], &S[1], &S[2], &S[3], &S[4], &S[5], &S[6], &S[7]) == 8) {
    nsets++;
    int occ[5] = {0}; /* bitmask over positions holding var v */
    for (int p = 0; p < 8; p++) for (int a = 0; a < ck[S[p]]; a++) occ[cv[S[p]][a]] |= 1 << p;
    /* candidate blocks: (v, nonempty proper submask of occ[v]) sorted by popcount */
    int bv[1024], bm[1024], nb = 0;
    for (int sz = 1; sz <= 8; sz++)
      for (int v = 0; v < 5; v++)
        for (int msk = occ[v]; msk; msk = (msk - 1) & occ[v])
          if (msk != occ[v] && __builtin_popcount(msk) == sz) { bv[nb] = v; bm[nb] = msk; nb++; }
    int found = 0;
    for (int x = 0; x < nb && !found; x++)
      for (int y = x + 1; y < nb && !found; y++) {
        if (bv[x] == bv[y] && (bm[x] & bm[y])) continue;
        for (int z = y + 1; z < nb && !found; z++) {
          int b[3] = {x, y, z}, ok = 1;
          for (int q = 0; q < 3 && ok; q++) for (int r = q + 1; r < 3; r++)
            if (bv[b[q]] == bv[b[r]] && (bm[b[q]] & bm[b[r]])) ok = 0;
          if (!ok) continue;
          for (int v = 0; v < 5 && ok; v++) { int used = 0; for (int q = 0; q < 3; q++) if (bv[b[q]] == v) used |= bm[b[q]]; if (used == occ[v]) ok = 0; }
          if (!ok) continue;
          for (int U = 0; U < 8 && ok; U++) {
            uint16_t cov = 0;
            for (int p = 0; p < 8; p++) {
              int j = S[p];
              for (int q = 0; q < 3; q++) if ((U >> q & 1) && (bm[b[q]] >> p & 1)) j = flipT[j][bv[b[q]]];
              cov |= K[j];
            }
            if (cov != 0xFFFF) ok = 0;
          }
          if (ok) {
            found = 1;
            for (int p = 0; p < 8; p++) printf("%d ", S[p]);
            printf("|");
            for (int q = 0; q < 3; q++) printf(" %d:%d", bv[b[q]], bm[b[q]]);
            printf("\n");
          }
        }
      }
    if (!found) { fails++; fprintf(stderr, "NO WITNESS:"); for (int p = 0; p < 8; p++) fprintf(stderr, " %d", S[p]); fprintf(stderr, "\n"); }
  }
  fprintf(stderr, "sets %d failures %d\n", nsets, fails);
  return 0;
}
