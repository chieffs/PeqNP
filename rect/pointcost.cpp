// Step 1 (per-point puzzle) for the 31x31 table. In a cover, charge each rectangle (S, L) equally to its |S| points:
// cost(P) = sum over rectangles containing P of 1/|S|, and the cover's size is sum_P cost(P). At P, the rectangles
// containing P must together contain all 25 lines missing P. So cost(P) >= c, where
//    c = min sum_i 1/|S_i| over families of all-0 rectangles (S_i, L_i) with P in S_i and union L_i = lines missing P,
// and every cover has at least 31 c rectangles (all points look alike under the symmetries). This program computes
// c exactly (HiGHS MIP), and also the best family, for P = row ROW (default 0). With --cols the same for a column.
#include <bits/stdc++.h>
#include "Highs.h"
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
int main(int argc, char** argv) {
    int P = argc > 2 ? atoi(argv[2]) : 0;
    FILE* f = fopen(argv[1], "r"); int n; if (fscanf(f, "%d", &n) != 1) return 1;
    // a rectangle restricted to row P: its line set B, weight 1/|S|; keep, per B, the largest |S|
    unordered_map<u64, int> best;
    for (int i = 0; i < n; i++) { u64 A, B; if (fscanf(f, "%llu %llu", &A, &B) != 2) return 1;
        if (!(A >> P & 1)) continue; int s = __builtin_popcountll(A); auto it = best.find(B); if (it == best.end() || it->second < s) best[B] = s; }
    fclose(f);
    // also every subset of a line set is allowed with the same |S| (a smaller rectangle) - not needed: covering is monotone
    vector<u64> Bs; vector<int> Ss; for (auto [B, s] : best) { Bs.push_back(B); Ss.push_back(s); }
    vector<int> lines; for (int j = 0; j < 31; j++) if (!((ROWS[P] >> j) & 1)) lines.push_back(j);
    int m = lines.size(), k = Bs.size();
    vector<HighsInt> start(k + 1, 0), index; vector<double> value;
    for (int c = 0; c < k; c++) { for (int r = 0; r < m; r++) if (Bs[c] >> lines[r] & 1) { index.push_back(r); value.push_back(1); } start[c + 1] = index.size(); }
    HighsLp lp; lp.num_col_ = k; lp.num_row_ = m; lp.sense_ = ObjSense::kMinimize;
    lp.col_cost_.resize(k); for (int c = 0; c < k; c++) lp.col_cost_[c] = 1.0 / Ss[c];
    lp.col_lower_.assign(k, 0); lp.col_upper_.assign(k, 1); lp.row_lower_.assign(m, 1); lp.row_upper_.assign(m, kHighsInf);
    lp.a_matrix_.format_ = MatrixFormat::kColwise; lp.a_matrix_.start_ = start; lp.a_matrix_.index_ = index; lp.a_matrix_.value_ = value;
    lp.integrality_.assign(k, HighsVarType::kInteger);
    Highs h; h.setOptionValue("output_flag", false); h.setOptionValue("mip_rel_gap", 0.0); h.passModel(lp); h.run();
    double c = h.getInfo().objective_function_value;
    printf("point %d: %d distinct line sets; min local cost c = %.6f  ->  every cover has >= 31 c = %.4f rectangles\n", P, k, c, 31 * c);
    auto& x = h.getSolution().col_value;
    for (int i = 0; i < k; i++) if (x[i] > 0.5) printf("  rectangle with %d points through P, covering %d of P's lines\n", Ss[i], __builtin_popcountll(Bs[i]));
}
