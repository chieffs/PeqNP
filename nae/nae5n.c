/* Enumerate 8-sets of the 60 canonical NAE clauses (2-3 distinct vars of 5; a clause equals its all-flipped
   twin, so the first literal is positive) that cover all 16 assignment classes (assignments modulo global
   flip: variable 4 fixed to 0), each clause with a private class, all 5 vars used.
   Prints clause index tuples; stderr: the clause table and count. */
#include <stdio.h>
#include <stdint.h>
static int nc, cv[64][3], cs[64][3], ck[64];
static uint16_t K[64];
static int ch[8];
static long found;
static void leaf(void) {
  for (int i = 0; i < 8; i++) {
    uint16_t o = 0;
    for (int j = 0; j < 8; j++) if (j != i) o |= K[ch[j]];
    if (!(K[ch[i]] & ~o)) return;
  }
  int used = 0;
  for (int i = 0; i < 8; i++) for (int t = 0; t < ck[ch[i]]; t++) used |= 1 << cv[ch[i]][t];
  if (used != 31) return;
  found++;
  for (int i = 0; i < 8; i++) printf("%d%c", ch[i], i < 7 ? ' ' : '\n');
}
static long nodes; static void rec(int d, int start, uint16_t cov) { nodes++;
  if (d == 8) { if (cov == 0xFFFF) leaf(); return; }
  for (int i = start; i <= nc - (8 - d); i++) {
    /* a clause adding nothing to the earlier ones has no private class in the final set */
    if (!(K[i] & ~cov)) continue;
    ch[d] = i;
    rec(d + 1, i + 1, cov | K[i]);
  }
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
          for (int u = 0; u < k; u++) {
            int x = ((a >> cv[nc][u]) & 1) ^ cs[nc][u];
            if (val0 < 0) val0 = x; else if (x != val0) eq = 0;
          }
          if (eq) km |= 1 << a;
        }
        K[nc] = km;
        fprintf(stderr, "clause %d:", nc);
        for (int u = 0; u < k; u++) fprintf(stderr, " %s%d", cs[nc][u] ? "-" : "+", cv[nc][u]);
        fprintf(stderr, "\n");
        nc++;
      }
    }
  rec(0, 0, 0);
  fprintf(stderr, "found %ld nodes %ld\n", found, nodes);
  return 0;
}
