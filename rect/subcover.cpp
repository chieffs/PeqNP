// Exact minimum cover of the zeros of a sub-table (chosen rows of the 31x31 table, all columns) by all-0
// rectangles: branch and bound. Branch on the uncovered zero with the fewest maximal rectangles through it;
// prune with a lower bound = a greedy fooling set among the uncovered zeros (zeros pairwise unable to share
// a rectangle each need their own). Maximal rectangles of the sub-table: closures over subsets of its rows.
// usage: subcover ROWMASK K       -> is there a cover with at most K rectangles? (prints one, or "none")
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
const int N = 31, MAXZ = 31 * 31, W = (MAXZ + 63) / 64;
typedef array<u64, W> BS;
vector<int> rowsSel; int nz; vector<pair<int,int>> Z; vector<BS> rectZ; vector<vector<int>> through;
vector<BS> fooledWith;   // zeros that cannot share a rectangle with zero z
long nodes = 0; int K; vector<int> chosen, answer;
static inline bool tst(const BS& b, int i) { return b[i >> 6] >> (i & 63) & 1; }
int lowerBound(const BS& unc) {
    // greedy clique in the fooled graph among uncovered zeros
    BS cand = unc; int c = 0;
    while (true) {
        int best = -1, bc = -1;
        for (int w = 0; w < W; w++) { u64 x = cand[w]; while (x) { int z = w * 64 + __builtin_ctzll(x); x &= x - 1;
            int d = 0; for (int k = 0; k < W; k++) d += __builtin_popcountll(cand[k] & fooledWith[z][k]);
            if (d > bc) { bc = d; best = z; } } }
        if (best < 0) break;
        c++; for (int k = 0; k < W; k++) cand[k] &= fooledWith[best][k];
    }
    return c;
}
bool rec(BS unc, int used) {
    nodes++;
    bool any = false; for (auto x : unc) if (x) { any = true; break; }
    if (!any) { answer = chosen; return true; }
    if (used + lowerBound(unc) > K) return false;
    // zero with fewest rectangles through it
    int bz = -1; size_t bn = SIZE_MAX;
    for (int w = 0; w < W; w++) { u64 x = unc[w]; while (x) { int z = w * 64 + __builtin_ctzll(x); x &= x - 1;
        if (through[z].size() < bn) { bn = through[z].size(); bz = z; } } }
    // order: rectangles covering the most uncovered zeros first
    vector<pair<int,int>> opts;
    for (int r : through[bz]) { int g = 0; for (int k = 0; k < W; k++) g += __builtin_popcountll(rectZ[r][k] & unc[k]); opts.push_back({-g, r}); }
    sort(opts.begin(), opts.end());
    for (auto [g, r] : opts) {
        BS nu; for (int k = 0; k < W; k++) nu[k] = unc[k] & ~rectZ[r][k];
        chosen.push_back(r);
        if (rec(nu, used + 1)) return true;
        chosen.pop_back();
    }
    return false;
}
int main(int argc, char** argv) {
    u64 rowMask = stoull(argv[1]); K = atoi(argv[2]);
    for (int i = 0; i < N; i++) if (rowMask >> i & 1) rowsSel.push_back(i);
    for (int i : rowsSel) for (int j = 0; j < N; j++) if (!((ROWS[i] >> j) & 1)) Z.push_back({i, j});
    nz = Z.size(); map<pair<int,int>, int> zid; for (int t = 0; t < nz; t++) zid[Z[t]] = t;
    // maximal rectangles of the sub-table: for every subset S of selected rows, cols = common zeros, rows = closure
    set<pair<u64,u64>> rects; int m = rowsSel.size();
    for (u64 s = 1; s < (1ULL << m); s++) {
        u64 cols = (1ULL << N) - 1; for (int b = 0; b < m; b++) if (s >> b & 1) cols &= ~ROWS[rowsSel[b]];
        if (!cols) continue;
        u64 rows = 0; for (int b = 0; b < m; b++) if ((ROWS[rowsSel[b]] & cols) == 0) rows |= 1ULL << rowsSel[b];
        rects.insert({rows, cols});
    }
    vector<pair<u64,u64>> R(rects.begin(), rects.end());
    rectZ.assign(R.size(), BS{}); through.assign(nz, {});
    for (size_t r = 0; r < R.size(); r++) for (int t = 0; t < nz; t++)
        if ((R[r].first >> Z[t].first & 1) && (R[r].second >> Z[t].second & 1)) { rectZ[r][t >> 6] |= 1ULL << (t & 63); through[t].push_back(r); }
    fooledWith.assign(nz, BS{});
    for (int a = 0; a < nz; a++) for (int b = 0; b < nz; b++)
        if (a != b && (((ROWS[Z[a].first] >> Z[b].second) & 1) || ((ROWS[Z[b].first] >> Z[a].second) & 1))) fooledWith[a][b >> 6] |= 1ULL << (b & 63);
    BS all{}; for (int t = 0; t < nz; t++) all[t >> 6] |= 1ULL << (t & 63);
    auto t0 = chrono::steady_clock::now();
    bool ok = rec(all, 0);
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("rows %d zeros %d maximal rectangles %zu  K=%d: %s  (nodes %ld, %.1fs)\n", m, nz, R.size(), K, ok ? "COVER" : "none", nodes, el);
    if (ok) for (int r : answer) printf("  rows %llx cols %llx\n", R[r].first, R[r].second);
}
