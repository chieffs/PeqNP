/* Count nodes of the lowest-uncovered-assignment search over 32 assignments (32-bit masks), with prunes:
   at most 8 clauses, every chosen clause keeps a private assignment among the chosen. */
#include <stdio.h>
#include <stdint.h>
static int nc, cv[64][3], cs[64][3], ck[64]; static uint32_t K[64];
static long nodes, leaves, valid; static int ch[8];
static void rec(int d, uint32_t cov) {
  nodes++;
  if (cov == 0xFFFFFFFFu) { leaves++; if (d == 8) valid++; return; }
  if (d == 8) return;
  int a = __builtin_ctz(~cov);
  for (int i = 0; i < nc; i++) {
    if (!(K[i] >> a & 1)) continue;
    ch[d] = i; int ok = 1;
    for (int x = 0; x <= d && ok; x++) { uint32_t o = 0; for (int y = 0; y <= d; y++) if (y != x) o |= K[ch[y]]; if (!(K[ch[x]] & ~o)) ok = 0; }
    if (ok) rec(d + 1, cov | K[i]);
  }
}
int main(void) {
  for (int k = 2; k <= 3; k++) for (int m = 0; m < 32; m++) { if (__builtin_popcount(m) != k) continue;
    int vs[3], t = 0; for (int v = 0; v < 5; v++) if (m >> v & 1) vs[t++] = v;
    for (int sg = 0; sg < (1 << (k - 1)); sg++) { ck[nc] = k;
      for (int u = 0; u < k; u++) { cv[nc][u] = vs[u]; cs[nc][u] = u == 0 ? 0 : (sg >> (u - 1)) & 1; }
      uint32_t km = 0;
      for (int a = 0; a < 32; a++) { int v0 = -1, eq = 1; for (int u = 0; u < k; u++) { int x = ((a >> cv[nc][u]) & 1) ^ cs[nc][u]; if (v0 < 0) v0 = x; else if (x != v0) eq = 0; } if (eq) km |= 1u << a; }
      K[nc++] = km; } }
  rec(0, 0);
  printf("nodes %ld leaves(full cover) %ld leaves with 8 clauses %ld\n", nodes, leaves, valid);
}
