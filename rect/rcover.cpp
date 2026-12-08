// Minimum covers of the zeros of the 31x31 table (L-meta-10008/10009) by all-0 rectangles: an exact MIP solved by
// HiGHS (native C++). Options restrict the search without assuming anything unproved:
//   --sym KEY       only covers invariant under the symmetry KEY of perms.txt (columns = rectangle orbits)
//   --minarea A     only rectangles of area >= A
//   --noconic       no rectangle of area 60 (conic x external lines, or its dual)
//   --force A:B     the cover contains this rectangle (symmetry breaking: e.g. WLOG one fixed conic)
//   --time T        time limit in seconds (default 600)
// usage: rcover RECTS [options]          RECTS: "count\nA B\n..." (row mask, column mask)
#include <bits/stdc++.h>
#include "Highs.h"
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
const int N = 31;
int main(int argc, char** argv) {
    string symKey; int minArea = 0; bool noConic = false; double tl = 600; vector<pair<u64,u64>> forced;
    u64 rowMask = (1ULL << 31) - 1, colMask = (1ULL << 31) - 1;
    for (int i = 2; i < argc; i++) {
        string a = argv[i];
        if (a == "--sym") symKey = argv[++i];
        else if (a == "--minarea") minArea = atoi(argv[++i]);
        else if (a == "--noconic") noConic = true;
        else if (a == "--time") tl = atof(argv[++i]);
        else if (a == "--rows") rowMask = stoull(argv[++i]);
        else if (a == "--cols") colMask = stoull(argv[++i]);
        else if (a == "--force") { string s = argv[++i]; auto p = s.find(':'); forced.push_back({stoull(s.substr(0, p)), stoull(s.substr(p + 1))}); }
    }
    FILE* f = fopen(argv[1], "r"); int n; if (fscanf(f, "%d", &n) != 1) return 1;
    vector<pair<u64,u64>> R; R.reserve(n);
    auto area = [](pair<u64,u64> r) { return __builtin_popcountll(r.first) * __builtin_popcountll(r.second); };
    for (int i = 0; i < n; i++) { u64 A, B; if (fscanf(f, "%llu %llu", &A, &B) != 2) return 1;
        int ar = __builtin_popcountll(A) * __builtin_popcountll(B);
        if (ar < minArea || (noConic && ar == 60)) continue; R.push_back({A, B}); }
    fclose(f);
    if (rowMask != (1ULL << 31) - 1 || colMask != (1ULL << 31) - 1) {   // a sub-table: restrict and dedupe
        set<pair<u64,u64>> S; for (auto r : R) { auto q = make_pair(r.first & rowMask, r.second & colMask); if (q.first && q.second) S.insert(q); }
        R.assign(S.begin(), S.end());
        // drop rectangles contained in another (they are never needed)
        vector<pair<u64,u64>> K; sort(R.begin(), R.end(), [](auto a, auto b){ return __builtin_popcountll(a.first)*__builtin_popcountll(a.second) > __builtin_popcountll(b.first)*__builtin_popcountll(b.second); });
        for (auto r : R) { bool dom = false; for (auto k : K) if ((r.first & ~k.first) == 0 && (r.second & ~k.second) == 0) { dom = true; break; } if (!dom) K.push_back(r); }
        R = K;
    }
    for (auto r : forced) if (find(R.begin(), R.end(), r) == R.end()) R.push_back(r);
    n = R.size();
    vector<int> rp(N), cp(N); iota(rp.begin(), rp.end(), 0); iota(cp.begin(), cp.end(), 0);
    if (!symKey.empty()) {
        ifstream g("perms.txt"); string line; bool ok = false;
        while (getline(g, line)) { istringstream is(line); string k; is >> k; if (k != symKey) continue;
            for (auto& x : rp) is >> x; for (auto& x : cp) is >> x; ok = true; }
        if (!ok) { fprintf(stderr, "no symmetry %s\n", symKey.c_str()); return 1; }
    }
    auto pm = [](u64 x, const vector<int>& p) { u64 y = 0; for (int i = 0; i < N; i++) if (x >> i & 1) y |= 1ULL << p[i]; return y; };
    auto key = [](pair<u64,u64> r) { return r.first << 31 | r.second; };
    unordered_map<u64,int> idx; idx.reserve(2 * n);
    for (int i = 0; i < n; i++) idx[key(R[i])] = i;
    vector<int> orbitOf(n, -1); vector<vector<int>> orbits;
    for (int i = 0; i < n; i++) {
        if (orbitOf[i] != -1) continue;
        vector<int> orb; auto x = R[i]; bool ok = true;
        while (true) { auto it = idx.find(key(x)); if (it == idx.end()) { ok = false; break; }
            if (orbitOf[it->second] != -1) break; orbitOf[it->second] = orbits.size(); orb.push_back(it->second);
            x = {pm(x.first, rp), pm(x.second, cp)}; }
        if (!ok) { for (int k : orb) orbitOf[k] = -2; continue; }
        orbits.push_back(orb);
    }
    // zero orbits
    int zid[N][N]; vector<pair<int,int>> zreps;
    for (auto& r : zid) for (auto& x : r) x = -1;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        if ((ROWS[i] >> j) & 1 || zid[i][j] >= 0 || !(rowMask >> i & 1) || !(colMask >> j & 1)) continue;
        int t = zreps.size(); zreps.push_back({i, j});
        int a = i, b = j; while (zid[a][b] < 0) { zid[a][b] = t; int a2 = rp[a], b2 = cp[b]; a = a2; b = b2; }
    }
    int m = zreps.size(), no = orbits.size();
    // columns: orbit o covers zero orbit t if one of its rectangles contains the representative
    vector<HighsInt> start(no + 1, 0), index; vector<double> value;
    for (int o = 0; o < no; o++) {
        vector<char> hit(m, 0);
        for (int k : orbits[o]) { auto [A, B] = R[k];
            for (int t = 0; t < m; t++) { auto [i, j] = zreps[t]; if ((A >> i & 1) && (B >> j & 1)) hit[t] = 1; } }
        for (int t = 0; t < m; t++) if (hit[t]) { index.push_back(t); value.push_back(1); }
        start[o + 1] = index.size();
    }
    HighsLp lp; lp.num_col_ = no; lp.num_row_ = m; lp.sense_ = ObjSense::kMinimize;
    lp.col_cost_.resize(no); lp.col_lower_.assign(no, 0); lp.col_upper_.assign(no, 1);
    for (int o = 0; o < no; o++) lp.col_cost_[o] = orbits[o].size();
    for (auto r : forced) { int o = orbitOf[idx[key(r)]]; if (o >= 0) lp.col_lower_[o] = 1; }
    lp.row_lower_.assign(m, 1); lp.row_upper_.assign(m, kHighsInf);
    lp.a_matrix_.format_ = MatrixFormat::kColwise; lp.a_matrix_.start_ = start; lp.a_matrix_.index_ = index; lp.a_matrix_.value_ = value;
    lp.integrality_.assign(no, HighsVarType::kInteger);
    Highs h; h.setOptionValue("output_flag", false); h.setOptionValue("time_limit", tl);
    h.setOptionValue("mip_rel_gap", 0.0);
    h.passModel(lp);
    printf("candidates %d, columns %d, zero rows %d%s%s%s\n", n, no, m, symKey.empty() ? "" : (" sym " + symKey).c_str(),
           noConic ? " noconic" : "", forced.empty() ? "" : " forced");
    fflush(stdout);
    auto t0 = chrono::steady_clock::now();
    h.run();
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    const HighsInfo& info = h.getInfo();
    printf("status %s, best cover %.0f, proven lower bound %.3f, %.1fs\n", h.modelStatusToString(h.getModelStatus()).c_str(),
           info.objective_function_value, info.mip_dual_bound, el);
    if (info.primal_solution_status) {
        auto& x = h.getSolution().col_value; int tot = 0;
        string fn = "rcover_" + to_string((int)llround(info.objective_function_value)) + (symKey.empty() ? "" : "_" + symKey) + ".txt";
        FILE* g = fopen(fn.c_str(), "w");
        for (int o = 0; o < no; o++) if (x[o] > 0.5) for (int k : orbits[o]) { fprintf(g, "%llu %llu\n", R[k].first, R[k].second); tot++; }
        fclose(g); printf("cover written: %s (%d rectangles)\n", fn.c_str(), tot);
    }
}
