// Width-bounded resolution saturation for ring-graph clause sets (fast version of ringres.py).
// Literal (v, true) = 2v, (v, false) = 2v+1. Clauses: {s+}, {t-}, for each w: {w-} + {y+ : y in N(w)},
// {w+} + {y- : y in N(w)}. Resolvents must be non-tautological and have <= W literals.
// Given clause processing order: smallest width first. Each processed clause is resolved against every
// previously processed clause, so every pair is tried once. Forward subsumption only (a new clause is
// dropped when some stored clause is a subset of it), which is sound for deciding refutation existence:
// if the saturation ends without the empty clause, no width-W refutation exists.
// usage: wres ring k m s t W [outfile]   or   wres cnf <file.cnf> W [outfile]
// (writes the derivation to outfile when one is found; DIMACS v -> literal 2v, -v -> 2v+1)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u64;   // exact key: 21 bits per literal, up to 6 literals

int W;
struct Cl { uint32_t l[8]; uint8_t n; int p1, p2, var; };
vector<Cl> C;
struct H { size_t operator()(u64 x) const { uint64_t a = (uint64_t)x ^ (uint64_t)(x >> 64) * 0x9e3779b97f4a7c15ULL; a ^= a >> 33; a *= 0xff51afd7ed558ccdULL; a ^= a >> 33; return a; } };
unordered_set<u64, H> seen;

u64 key(const uint32_t* l, int n) {
    u64 k = (u64)n;
    for (int i = 0; i < n; i++) k = (k << 21) | (u64)(l[i] + 1);   // exact for n <= 6, literals < 2^21 - 1
    return k;
}

bool subsumed(const uint32_t* l, int n) {
    uint32_t sub[8];
    for (int mask = 1; mask < (1 << n); mask++) {  // includes full set (duplicate check)
        int c = 0;
        for (int i = 0; i < n; i++) if (mask >> i & 1) sub[c++] = l[i];
        if (seen.count(key(sub, c))) return true;
    }
    return false;
}

int add(const uint32_t* l, int n, int p1, int p2, int var) {
    if (subsumed(l, n)) return -1;
    Cl c; memcpy(c.l, l, n * sizeof(uint32_t)); c.n = n; c.p1 = p1; c.p2 = p2; c.var = var;
    C.push_back(c); seen.insert(key(l, n));
    return (int)C.size() - 1;
}

int main(int argc, char** argv) {
    vector<vector<uint32_t>> init;
    const char* out = nullptr;
    int nlit = 0;
    if (string(argv[1]) == "ring") {
        int k = atoi(argv[2]), m = atoi(argv[3]), s = atoi(argv[4]), t = atoi(argv[5]); W = atoi(argv[6]);
        out = argc > 7 ? argv[7] : nullptr;
        int n = k * m; nlit = 2 * n + 2;
        vector<vector<int>> N(n);
        for (int v = 0; v < n; v++) {
            N[v].push_back((v / m) * m + (v % m + 1) % m);
            if ((v % m) % 2 == 0 && v / m + 1 < k) N[v].push_back(v + m);
            if ((v % m) % 2 == 1 && 1 <= v / m) N[v].push_back(v - m);
        }
        init.push_back({(uint32_t)(2 * s)}); init.push_back({(uint32_t)(2 * t + 1)});
        for (int w = 0; w < n; w++) {
            vector<uint32_t> a{(uint32_t)(2 * w + 1)}, b{(uint32_t)(2 * w)};
            for (int y : N[w]) { a.push_back(2 * y); b.push_back(2 * y + 1); }
            init.push_back(a); init.push_back(b);
        }
    } else {
        FILE* f = fopen(argv[2], "r"); W = atoi(argv[3]); out = argc > 4 ? argv[4] : nullptr;
        char buf[1 << 16]; vector<uint32_t> cur;
        while (fgets(buf, sizeof buf, f)) {
            if (buf[0] == 'c' || buf[0] == 'p') continue;
            char* p = buf; char* e;
            for (long x = strtol(p, &e, 10); p != e; p = e, x = strtol(p, &e, 10)) {
                if (x == 0) { init.push_back(cur); cur.clear(); }
                else { uint32_t l = x > 0 ? 2 * x : 2 * (-x) + 1; cur.push_back(l); nlit = max(nlit, (int)l + 2); }
            }
        }
        fclose(f);
    }
    if (W > 6) { fprintf(stderr, "width at most 6\n"); return 2; }
    for (auto& v : init) {
        sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
        bool taut = false; for (size_t x = 0; x + 1 < v.size(); x++) if ((v[x] ^ 1) == v[x + 1]) taut = true;
        if (taut) continue;
        if ((int)v.size() > 6) { fprintf(stderr, "input clause wider than 6 literals: not representable\n"); return 2; }
        add(v.data(), v.size(), -1, -1, -1);
    }
    // buckets by width; index of processed clauses by literal
    vector<vector<int>> bucket(W + 1);
    vector<char> queued;
    vector<vector<int>> idx(nlit);
    size_t done = 0;
    auto enqueue = [&](int i) { bucket[C[i].n].push_back(i); };
    for (int i = 0; i < (int)C.size(); i++) enqueue(i);
    auto t0 = chrono::steady_clock::now();
    int goal = -1;
    vector<uint32_t> r; r.reserve(16);
    while (goal < 0) {
        int b = 0; while (b <= W && bucket[b].empty()) b++;
        if (b > W) break;
        int q = bucket[b].back(); bucket[b].pop_back();
        // a clause may have become subsumed by a shorter one found later: skip it (sound: the shorter one is processed)
        { bool sub = false; Cl& c = C[q]; uint32_t tmp[8];
          for (int mask = 1; mask < (1 << c.n) - 1 && !sub; mask++) { int cc = 0; for (int i = 0; i < c.n; i++) if (mask >> i & 1) tmp[cc++] = c.l[i]; if (seen.count(key(tmp, cc))) sub = true; }
          if (sub) continue; }
        Cl c = C[q];
        for (int a = 0; a < c.n && goal < 0; a++) {
            int l = c.l[a];
            const vector<int>& part = idx[l ^ 1];
            for (size_t pi = 0; pi < part.size() && goal < 0; pi++) {
                int j = part[pi];
                const Cl& d = C[j];
                r.clear();
                for (int x = 0; x < c.n; x++) if (c.l[x] != l) r.push_back(c.l[x]);
                for (int x = 0; x < d.n; x++) if (d.l[x] != (l ^ 1)) r.push_back(d.l[x]);
                sort(r.begin(), r.end()); r.erase(unique(r.begin(), r.end()), r.end());
                if ((int)r.size() > W) continue;
                bool taut = false;
                for (size_t x = 0; x + 1 < r.size(); x++) if ((r[x] ^ 1) == r[x + 1]) { taut = true; break; }
                if (taut) continue;
                int pos = (l % 2 == 0) ? q : j, neg = (l % 2 == 0) ? j : q;
                int id = add(r.data(), r.size(), pos, neg, l >> 1);
                if (id >= 0) { enqueue(id); if (r.empty()) goal = id; }
            }
        }
        for (int a = 0; a < c.n; a++) idx[c.l[a]].push_back(q);
        if (++done % 200000 == 0) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "  processed %zu stored %zu %.0fs\n", done, C.size(), el);
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (goal < 0) { printf("SATURATED without empty clause: stored %zu processed %zu %.1fs\n", C.size(), done, el); return 0; }
    // collect derivation
    vector<int> need, st{goal}; vector<char> mark(C.size(), 0);
    while (!st.empty()) { int i = st.back(); st.pop_back(); if (mark[i]) continue; mark[i] = 1; need.push_back(i); if (C[i].p1 >= 0) { st.push_back(C[i].p1); st.push_back(C[i].p2); } }
    sort(need.begin(), need.end());
    int res = 0; for (int i : need) if (C[i].p1 >= 0) res++;
    printf("REFUTATION: %zu clauses, %d resolutions, stored %zu, %.1fs\n", need.size(), res, C.size(), el);
    if (out) {
        FILE* f = fopen(out, "w");
        for (int i : need) {
            fprintf(f, "%d :", i);
            for (int x = 0; x < C[i].n; x++) fprintf(f, " %d", C[i].l[x]);
            fprintf(f, " | %d %d %d\n", C[i].p1, C[i].p2, C[i].var);
        }
        fclose(f);
    }
}
