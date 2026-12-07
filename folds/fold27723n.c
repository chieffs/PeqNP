/* Exhaustive fold search for L-lib-27723. Cl: 14 monotone 3-edges on 12 vertices (minimal non-2-colourable).
   A fold with k <= 16 edges: k rows, each a copy of a Cl row (every Cl row at least once, k-14 extra copies),
   k fold vertices, each slot (row, position) assigned a fold vertex lying over the slot's Cl vertex.
   The fold must be non-2-colourable and minimal (every row removal colourable).
   Search: Cl vertices in order; for each, a set partition of its slots into blocks (restricted growth); total
   blocks = k. Prune: the coarsest completion (remaining vertices unsplit) must stay non-2-colourable, since
   refining a partition only makes colouring easier. usage: fold27723 k */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int E[14][3] = {{0,1,2},{1,3,4},{2,4,5},{4,6,7},{6,8,9},{1,9,10},{11,3,10},{11,1,6},{3,2,7},{2,6,10},{1,8,7},{3,5,9},{11,2,9},{0,4,10}};
static int K, nrows, rowsrc[20];
static int slotv[20][3];          /* fold vertex id of each slot */
static int occ[12][64][2], nocc[12];   /* slots of each Cl vertex: (row, pos) */
static long found, nodes;
static int ccol[20];
/* is the hypergraph (rows with given vertex ids, nv vertices) 2-colourable? backtracking */
static int nvv, rv[20][3], nr;
static int col[40];
static int okrow(int r) { int a = col[rv[r][0]], b = col[rv[r][1]], c = col[rv[r][2]];
  if (a < 0 || b < 0 || c < 0) return 1; return !(a == b && b == c); }
static int vrows[40][20], nvr[40];
static int bt(int v) {
  if (v == nvv) return 1;
  for (int c = 0; c < 2; c++) {
    if (v == 0 && c == 1) break;
    col[v] = c; int ok = 1;
    for (int t = 0; t < nvr[v] && ok; t++) ok = okrow(vrows[v][t]);
    if (ok && bt(v + 1)) { col[v] = -1; return 1; }
  }
  col[v] = -1; return 0;
}
static int colourable(int skip) {
  nr = 0; for (int r = 0; r < nrows; r++) if (r != skip) { for (int p = 0; p < 3; p++) rv[nr][p] = slotv[r][p]; nr++; }
  for (int v = 0; v < nvv; v++) { nvr[v] = 0; col[v] = -1; }
  for (int r = 0; r < nr; r++) for (int p = 0; p < 3; p++) { int v = rv[r][p]; int dup = 0;
    for (int t = 0; t < nvr[v]; t++) if (vrows[v][t] == r) dup = 1; if (!dup) vrows[v][nvr[v]++] = r; }
  return bt(0);
}
/* current partial assignment: Cl vertices < cur are split; base ids */
static int blockOf[12][64];
static int assign_and_check(int cur, int nb) {
  /* vertices < cur: their blocks already numbered; vertices >= cur: one block each, ids after nb */
  int id = nb;
  int extraId[12];
  for (int v = cur; v < 12; v++) extraId[v] = id++;
  for (int v = 0; v < 12; v++) for (int t = 0; t < nocc[v]; t++) {
    int r = occ[v][t][0], p = occ[v][t][1];
    slotv[r][p] = v < cur ? blockOf[v][t] : extraId[v];
  }
  nvv = id;
  return colourable(-1);
}
static int rgs[64];
static void rec(int v, int nb) {
  nodes++;
  if (!assign_and_check(v, nb)) {} else return;   /* coarsest completion colourable: prune */
  if (v == 12) {
    if (nb != K) return;
    if (!getenv("NOMIN")) { for (int r = 0; r < nrows; r++) if (!colourable(r)) return; }
    found++;
    if (found <= 3) {
      printf("FOLD k=%d:", K);
      for (int r = 0; r < nrows; r++) printf(" [%d,%d,%d]->row%d", slotv[r][0], slotv[r][1], slotv[r][2], rowsrc[r]);
      printf("\n"); fflush(stdout);
    }
    return;
  }
  int n = nocc[v];
  /* enumerate restricted growth strings for n slots; blocks used b; need nb + b + (12 - v - 1) <= K */
  int maxb = K - nb - (12 - v - 1);
  if (maxb < 1) return;
  rgs[0] = 0;
  /* iterative enumeration */
  int a[64], m[64];
  for (int i = 0; i < n; i++) { a[i] = 0; m[i] = 0; }
  while (1) {
    int b = 0; for (int i = 0; i < n; i++) if (a[i] + 1 > b) b = a[i] + 1;
    if (b <= maxb) {
      for (int t = 0; t < n; t++) blockOf[v][t] = nb + a[t];
      /* slots of v in the same row must be distinct (cannot happen: a row has v once) */
      rec(v + 1, nb + b);
    }
    /* next RGS */
    int i = n - 1;
    while (i > 0) {
      int mx = 0; for (int j = 0; j < i; j++) if (a[j] > mx) mx = a[j];
      if (a[i] <= mx) { a[i]++; for (int j = i + 1; j < n; j++) a[j] = 0; break; }
      i--;
    }
    if (i == 0) break;
  }
}
int main(int argc, char **argv) {
  K = atoi(argv[1]);
  int extra = K - 14;
  /* choose multiset of extra rows: indices e1 <= e2 <= ... */
  int ex[4] = {0, 0, 0, 0};
  long total = 0;
  while (1) {
    nrows = 0;
    for (int r = 0; r < 14; r++) rowsrc[nrows++] = r;
    for (int t = 0; t < extra; t++) rowsrc[nrows++] = ex[t];
    memset(nocc, 0, sizeof nocc);
    for (int r = 0; r < nrows; r++) for (int p = 0; p < 3; p++) { int v = E[rowsrc[r]][p]; occ[v][nocc[v]][0] = r; occ[v][nocc[v]][1] = p; nocc[v]++; }
    long before = found;
    rec(0, 0);
    if (extra) { fprintf(stderr, "extra rows"); for (int t = 0; t < extra; t++) fprintf(stderr, " %d", ex[t]); fprintf(stderr, ": folds %ld (nodes %ld)\n", found - before, nodes); }
    total++;
    /* next multiset */
    int t = extra - 1;
    while (t >= 0 && ex[t] == 13) t--;
    if (t < 0) break;
    ex[t]++; for (int s = t + 1; s < extra; s++) ex[s] = ex[t];
  }
  printf("k=%d: %ld folds over %ld row multisets, %ld nodes\n", K, found, total, nodes);
  return 0;
}
