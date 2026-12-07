/* Node count of the lowest-uncovered search from a fixed first clause, with or without the private prune. */
#include <stdio.h>
#include <stdint.h>
static int nc; static uint32_t K[64]; static long nodes, leaves; static int ch[9], prv;
static int okadd(int d, int i) { ch[d] = i;
  for (int x = 0; x <= d; x++) { uint32_t o = 0; for (int y = 0; y <= d; y++) if (y != x) o |= K[ch[y]]; if (!(K[ch[x]] & ~o)) return 0; } return 1; }
static void rec(int d, uint32_t cov) {
  nodes++;
  if (cov == 0xFFFFFFFFu) { if (d == 8) leaves++; return; }
  if (d == 8) return;
  int a = __builtin_ctz(~cov);
  for (int i = 0; i < nc; i++) if ((K[i] >> a & 1) && (!prv || okadd(d, i))) { ch[d] = i; rec(d + 1, cov | K[i]); }
}
int main(void) {
  for (int k = 2; k <= 3; k++) for (int m = 0; m < 32; m++) { if (__builtin_popcount(m) != k) continue;
    int vs[3], t = 0, cv[3], cs[3]; for (int v = 0; v < 5; v++) if (m >> v & 1) vs[t++] = v;
    for (int sg = 0; sg < (1 << (k - 1)); sg++) {
      for (int u = 0; u < k; u++) { cv[u] = vs[u]; cs[u] = u == 0 ? 0 : (sg >> (u - 1)) & 1; }
      uint32_t km = 0;
      for (int a = 0; a < 32; a++) { int v0 = -1, eq = 1; for (int u = 0; u < k; u++) { int x = ((a >> cv[u]) & 1) ^ cs[u]; if (v0 < 0) v0 = x; else if (x != v0) eq = 0; } if (eq) km |= 1u << a; }
      K[nc++] = km; } }
  for (prv = 1; prv >= 0; prv--) for (int c0 = 0; c0 <= 20; c0 += 20) {
    nodes = leaves = 0; ch[0] = c0; rec(1, K[c0]);
    printf("private prune %d start %d nodes %ld leaves %ld\n", prv, c0, nodes, leaves); }
}
