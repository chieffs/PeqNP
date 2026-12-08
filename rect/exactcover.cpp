// Exact minimum cover of the zeros of the 31x31 table (L-meta-10008/10009) by all-0 rectangles, by incremental
// SAT (CaDiCaL library) with a totalizer counter: one variable per candidate rectangle (or per orbit of
// rectangles under a symmetry, weighted by orbit size), one clause per zero (per zero orbit), and the bound
// "at most K" given as an assumption, so K goes down without rebuilding anything.
// usage: exactcover RECTS KMAX KMIN [GEN]     RECTS: file "count\nA B\n..." (row mask, column mask)
//        GEN: a line of perms.txt ("key r0..r30 c0..c30"): search only covers invariant under that symmetry
// prints, for each K from KMAX down: SAT (with the cover) or UNSAT, and the time.
#include <bits/stdc++.h>
#include "cadical.hpp"
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
const int N = 31;

// totalizer: out[i] true iff at least i+1 of the inputs are true (only the "=>" direction is needed for <= K)
struct Tot {
    CaDiCaL::Solver& S; int& top;
    Tot(CaDiCaL::Solver& s, int& t) : S(s), top(t) {}
    vector<int> build(const vector<int>& in, int cap) {
        if (in.size() <= 1) return in;
        size_t h = in.size() / 2;
        vector<int> a = build(vector<int>(in.begin(), in.begin() + h), cap);
        vector<int> b = build(vector<int>(in.begin() + h, in.end()), cap);
        int m = min<int>(a.size() + b.size(), cap);
        vector<int> o(m);
        for (int i = 0; i < m; i++) o[i] = ++top;
        for (int i = 0; i <= (int)a.size(); i++)
            for (int j = 0; j <= (int)b.size(); j++) {
                if (i + j == 0) continue;
                int k = min(i + j, m);
                // a_i and b_j -> o_{i+j}
                if (i) S.add(-a[i - 1]);
                if (j) S.add(-b[j - 1]);
                S.add(o[k - 1]); S.add(0);
            }
        return o;
    }
};

int main(int argc, char** argv) {
    const char* rf = argv[1]; int KMAX = atoi(argv[2]), KMIN = atoi(argv[3]);
    FILE* f = fopen(rf, "r"); int n; if (fscanf(f, "%d", &n) != 1) return 1;
    vector<pair<u64, u64>> R(n);
    for (auto& r : R) if (fscanf(f, "%llu %llu", &r.first, &r.second) != 2) return 1;
    fclose(f);
    vector<int> rp(N), cp(N); bool sym = false;
    if (argc > 4) {   // find the generator line
        ifstream g("perms.txt"); string line;
        while (getline(g, line)) {
            istringstream is(line); string key; is >> key;
            if (key != argv[4]) continue;
            for (int i = 0; i < N; i++) is >> rp[i];
            for (int j = 0; j < N; j++) is >> cp[j];
            sym = true;
        }
        if (!sym) { fprintf(stderr, "no generator %s\n", argv[4]); return 1; }
    } else { for (int i = 0; i < N; i++) rp[i] = cp[i] = i; }
    auto pm = [](u64 x, const vector<int>& p) { u64 y = 0; for (int i = 0; i < N; i++) if (x >> i & 1) y |= 1ULL << p[i]; return y; };
    auto t0 = chrono::steady_clock::now();
    // orbits of rectangles (only those whose whole orbit is among the candidates)
    unordered_map<u64, int> idx; idx.reserve(n * 2);
    auto key = [](pair<u64, u64> r) { return r.first << 31 | r.second; };
    for (int i = 0; i < n; i++) idx[key(R[i])] = i;
    vector<int> orbitOf(n, -1); vector<vector<int>> orbits;
    for (int i = 0; i < n; i++) {
        if (orbitOf[i] >= 0) continue;
        vector<int> orb; auto x = R[i]; bool ok = true;
        while (true) {
            auto it = idx.find(key(x));
            if (it == idx.end()) { ok = false; break; }
            if (orbitOf[it->second] >= 0) break;
            orbitOf[it->second] = orbits.size(); orb.push_back(it->second);
            x = {pm(x.first, rp), pm(x.second, cp)};
        }
        if (!ok) { for (int k : orb) orbitOf[k] = -2; continue; }
        orbits.push_back(orb);
    }
    // zero orbits
    vector<pair<int, int>> zreps; set<pair<int, int>> zseen;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        if ((ROWS[i] >> j) & 1) continue;
        if (zseen.count({i, j})) continue;
        zreps.push_back({i, j});
        int a = i, b = j;
        while (!zseen.count({a, b})) { zseen.insert({a, b}); int a2 = rp[a], b2 = cp[b]; a = a2; b = b2; }
    }
    CaDiCaL::Solver S; int top = orbits.size();
    // coverage: zero-orbit representative covered by some orbit containing a rectangle that contains it
    for (auto [i, j] : zreps) {
        for (size_t o = 0; o < orbits.size(); o++) {
            for (int k : orbits[o]) if ((R[k].first >> i & 1) && (R[k].second >> j & 1)) { S.add(o + 1); break; }
        }
        S.add(0);
    }
    // weighted sequential counter: C[o][j] (j = 1..KMAX+1) <- the chosen orbits among the first o weigh >= j
    int m = orbits.size(), cap = KMAX + 1;
    vector<int> prev(cap + 1, 0), cur(cap + 1, 0);
    for (int o = 0; o < m; o++) {
        int w = orbits[o].size(), x = o + 1;
        for (int j = 1; j <= cap; j++) cur[j] = ++top;
        for (int j = 1; j <= cap; j++) {
            if (prev[j]) { S.add(-prev[j]); S.add(cur[j]); S.add(0); }
            if (j <= w) { S.add(-x); S.add(cur[j]); S.add(0); }
            else if (prev[j - w]) { S.add(-x); S.add(-prev[j - w]); S.add(cur[j]); S.add(0); }
        }
        prev = cur;
    }
    vector<int> out(prev.begin() + 1, prev.end());   // out[K] = "weight >= K+1"
    double tb = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("candidates %d, orbits %zu, zero orbits %zu, built in %.1fs\n", n, orbits.size(), zreps.size(), tb);
    fflush(stdout);
    for (int K = KMAX; K >= KMIN; K--) {
        S.assume(-out[K]);   // not (weight >= K+1)
        auto t1 = chrono::steady_clock::now();
        int r = S.solve();
        double ts = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
        if (r == 10) {
            vector<int> ch; int tot = 0;
            for (size_t o = 0; o < orbits.size(); o++) if (S.val(o + 1) > 0) { ch.push_back(o); tot += orbits[o].size(); }
            printf("K %d: SAT (cover of %d rectangles) %.1fs\n", K, tot, ts);
            string fn = string("cover_K") + to_string(tot) + (sym ? string("_") + argv[4] : string("")) + ".txt";
            FILE* g = fopen(fn.c_str(), "w");
            for (int o : ch) for (int k : orbits[o]) fprintf(g, "%llu %llu\n", R[k].first, R[k].second);
            fclose(g);
            K = min(K, tot);
        } else { printf("K %d: UNSAT %.1fs\n", K, ts); fflush(stdout); break; }
        fflush(stdout);
    }
}
