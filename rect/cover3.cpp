// Local search for a cover of the zeros of the 31x31 table by K maximal all-0 rectangles.
// Input rects.txt (row mask, col mask per line). Objective: uncovered zeros (0 = a cover).
// Move: drop the rectangle whose removal loses least, add the rectangle covering most uncovered zeros
// (with tabu and random restarts / perturbation).  usage: cover K seconds seed
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
const int W = 13;
int main(int argc, char** argv) {
    int K = atoi(argv[1]); double secs = atof(argv[2]); mt19937_64 rng(atoll(argv[3]));
    int id[31][31]; int nz = 0;
    for (int i = 0; i < 31; i++) for (int j = 0; j < 31; j++) id[i][j] = ((ROWS[i] >> j) & 1) ? -1 : nz++;
    FILE* f = fopen(argc > 4 ? argv[4] : "rects.txt", "r"); int n; fscanf(f, "%d", &n);
    vector<array<u64, W>> R(n); vector<pair<u64,u64>> AB(n);
    for (int r = 0; r < n; r++) {
        u64 A, B; fscanf(f, "%llu %llu", &A, &B); AB[r] = {A, B}; R[r].fill(0);
        for (int i = 0; i < 31; i++) if (A >> i & 1) for (int j = 0; j < 31; j++) if (B >> j & 1) { int z = id[i][j]; R[r][z / 64] |= 1ULL << (z % 64); }
    }
    // index: rectangles containing each zero
    vector<vector<int>> inz(nz);
    for (int r = 0; r < n; r++) for (int w = 0; w < W; w++) { u64 x = R[r][w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; inz[w * 64 + b].push_back(r); } }
    vector<int> cnt(nz, 0), sol(K); vector<long> wt(nz, 1);
    int nforced = 0;
    if (argc > 5) {   // forced rectangles: their zeros count as covered
        FILE* g = fopen(argv[5], "r"); u64 A, B;
        while (fscanf(g, "%llu %llu", &A, &B) == 2) { nforced++;
            for (int i = 0; i < 31; i++) if (A >> i & 1) for (int j = 0; j < 31; j++) if (B >> j & 1) cnt[id[i][j]] += 1000; }
        fclose(g); fprintf(stderr, "forced %d\n", nforced);
    }
    for (int k = 0; k < K; k++) sol[k] = rng() % n;
    auto addr = [&](int r, int d) { for (int w = 0; w < W; w++) { u64 x = R[r][w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; cnt[w * 64 + b] += d; } } };
    for (int k = 0; k < K; k++) addr(sol[k], 1);
    auto unc = [&]() { int u = 0; for (int z = 0; z < nz; z++) u += cnt[z] == 0; return u; };
    int best = unc(); vector<int> bestSol = sol;
    auto t0 = chrono::steady_clock::now(); long it = 0;
    vector<long> tabu(n, -1);
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
        it++;
        // remove the rectangle with least weighted unique coverage (not just added)
        int kk = 0; long lo = LONG_MAX;
        for (int k = 0; k < K; k++) {
            if (tabu[sol[k]] > it) continue;
            long u = 0; for (int w = 0; w < W; w++) { u64 x = R[sol[k]][w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; if (cnt[w * 64 + b] == 1) u += wt[w * 64 + b]; } }
            if (u < lo || (u == lo && rng() % 2)) { lo = u; kk = k; }
        }
        addr(sol[kk], -1); tabu[sol[kk]] = it + 2;
        // add: among rectangles containing a random uncovered zero, the best weighted gain
        vector<int> U; for (int z = 0; z < nz; z++) if (!cnt[z]) U.push_back(z);
        int z0 = U[rng() % U.size()];
        int br = -1; long bg = -1;
        for (int r : inz[z0]) {
            if (tabu[r] > it) continue;
            long g = 0; for (int w = 0; w < W; w++) { u64 x = R[r][w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; if (!cnt[w * 64 + b]) g += wt[w * 64 + b]; } }
            if (g > bg || (g == bg && rng() % 2)) { bg = g; br = r; }
        }
        if (br < 0) br = inz[z0][rng() % inz[z0].size()];
        sol[kk] = br; addr(br, 1); tabu[br] = it + 3;
        int cur = 0; for (int z = 0; z < nz; z++) if (!cnt[z]) { cur++; wt[z]++; }
        if (cur < best) { best = cur; bestSol = sol; fprintf(stderr, "it %ld uncovered %d %.0fs\n", it, best, chrono::duration<double>(chrono::steady_clock::now() - t0).count()); }
        if (best == 0) break;
    }
    printf("K %d best uncovered %d\n", K, best);
    for (int k = 0; k < K; k++) printf("%llu %llu\n", AB[bestSol[k]].first, AB[bestSol[k]].second);
}
