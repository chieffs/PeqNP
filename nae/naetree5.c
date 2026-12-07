/* Node counts for search variants over 16 classes (var 4 fixed 0). mode bit0: branch on uncovered class with
   fewest candidates (instead of lowest); bit1: counting prune (uncovered classes <= max coverage of 8-d clauses,
   where a 2-clause covers 8 and a 3-clause 4). Candidates: clauses covering the class and keeping every chosen
   clause private (incl. itself). */
#include <stdio.h>
#include <stdint.h>
static int nc, ck[64]; static uint16_t K[64]; static long nodes, leaves; static int ch[8], mode;
static int okadd(int d, int i) {
  ch[d] = i;
  for (int x = 0; x <= d; x++) { uint16_t o = 0; for (int y = 0; y <= d; y++) if (y != x) o |= K[ch[y]]; if (!(K[ch[x]] & ~o)) return 0; }
  return 1;
}
static void rec(int d, uint16_t cov) {
  nodes++;
  if (cov == 0xFFFF) { if (d == 8) leaves++; return; }
  if (d == 8) return;
  if (mode & 2) { int un = 16 - __builtin_popcount(cov); if (un > 8 * (8 - d)) return; }
  int best = -1, bc = 99;
  for (int a = 0; a < 16; a++) if (!(cov >> a & 1)) {
    if (!(mode & 1)) { best = a; break; }
    int c = 0; for (int i = 0; i < nc; i++) if ((K[i] >> a & 1) && okadd(d, i)) c++;
    if (c < bc) { bc = c; best = a; }
  }
  for (int i = 0; i < nc; i++) if ((K[i] >> best & 1) && (mode & 4 ? 1 : okadd(d, i))) rec(d + 1, cov | K[i]);
}
int main(int argc, char **argv) {
  for (int k = 2; k <= 3; k++) for (int m = 0; m < 32; m++) { if (__builtin_popcount(m) != k) continue;
    int vs[3], t = 0, cv[3], cs[3]; for (int v = 0; v < 5; v++) if (m >> v & 1) vs[t++] = v;
    for (int sg = 0; sg < (1 << (k - 1)); sg++) { ck[nc] = k;
      for (int u = 0; u < k; u++) { cv[u] = vs[u]; cs[u] = u == 0 ? 0 : (sg >> (u - 1)) & 1; }
      uint16_t km = 0;
      for (int a = 0; a < 16; a++) { int v0 = -1, eq = 1; for (int u = 0; u < k; u++) { int x = ((a >> cv[u]) & 1) ^ cs[u]; if (v0 < 0) v0 = x; else if (x != v0) eq = 0; } if (eq) km |= 1 << a; }
      K[nc++] = km; } }
  for (int st = 0; st < 2; st++) { int c0 = st == 0 ? 0 : 20; FILE *f = fopen(st == 0 ? "reps_0.txt" : "reps_20.txt", "r"); int r; long tn = 0, tl = 0;
    while (fscanf(f, "%d", &r) == 1) { mode = 4; nodes = leaves = 0; ch[0] = c0;
      if (r == -5) {} ; nodes = 0; rec(1, K[c0]); break;
      printf("start %d rep %d nodes %ld leaves %ld\n", c0, r, nodes, leaves); tn += nodes; tl += leaves; }
    printf("start %d total nodes %ld leaves %ld\n", c0, tn, tl); }
}
