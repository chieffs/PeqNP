// SLIM: SAT-based local improvement of fan-in-two AND/OR/NOT circuits (after Kulikov, Pechenev, Slezkin, MFCS 2022).
// Take a correct circuit, cut out a window (a few gates and the wires they read from outside), compute what the
// window must do on the input patterns that actually reach it (the rest are don't-cares), and ask CaDiCaL for a
// window with fewer gates doing the same; splice it in, simplify, repeat until no window improves.
// Constraints kept: at most MAXNOT NOT gates in the whole circuit (0 = monotone), gates read earlier wires only.
//
// usage: slim SPEC CIRCUIT MAXNOT [WMAX] [KIN] [SEED]
//   SPEC:    "n R\n" then R lines "bits target" (bits: n chars 0/1, input 0 first)
//   CIRCUIT: "s out\n" then s lines "op a b" (op: and/or/not; not reads a; wires 0..n-1 inputs, n+j gate j)
//   WMAX: largest window (default 7 gates); KIN: most window inputs (default 7)
// prints the best circuit found (same format) to stdout; progress on stderr.
#include <bits/stdc++.h>
#include "cadical.hpp"
using namespace std;
typedef unsigned long long u64;
enum Op { AND = 0, OR = 1, NOT = 2 };
struct Gate { int op, a, b; };
int n, R; vector<vector<char>> X; vector<char> Y; int MAXNOT;
const int RW = 64;   // rows per word
typedef vector<u64> Vec;
int words() { return (R + RW - 1) / RW; }
vector<Vec> simulate(const vector<Gate>& G) {
    int W = words(); vector<Vec> v(n + G.size(), Vec(W, 0));
    for (int i = 0; i < n; i++) for (int r = 0; r < R; r++) if (X[r][i]) v[i][r / RW] |= 1ULL << (r % RW);
    for (size_t j = 0; j < G.size(); j++) { auto& o = v[n + j]; auto& A = v[G[j].a]; auto& B = v[G[j].b];
        for (int w = 0; w < W; w++) o[w] = G[j].op == AND ? (A[w] & B[w]) : G[j].op == OR ? (A[w] | B[w]) : ~A[w]; }
    // clear the unused bits of the last word
    if (R % RW) for (auto& x : v) x[W - 1] &= (1ULL << (R % RW)) - 1;
    return v;
}
bool correct(const vector<Gate>& G, int out) {
    auto v = simulate(G); for (int r = 0; r < R; r++) if (((v[out][r / RW] >> (r % RW)) & 1) != (u64)Y[r]) return false; return true;
}
int notCount(const vector<Gate>& G) { int c = 0; for (auto& g : G) c += g.op == NOT; return c; }
// remove gates that the output does not depend on; renumber
void prune(vector<Gate>& G, int& out) {
    int s = G.size(); vector<char> live(n + s, 0); live[out] = 1;
    for (int j = s - 1; j >= 0; j--) if (live[n + j]) { live[G[j].a] = 1; live[G[j].b] = 1; }
    vector<int> id(n + s); for (int i = 0; i < n; i++) id[i] = i;
    vector<Gate> H; for (int j = 0; j < s; j++) if (live[n + j]) { id[n + j] = n + H.size(); H.push_back({G[j].op, id[G[j].a], id[G[j].b]}); }
    out = id[out]; G = H;
}
// exact synthesis of a window: m inputs with values IN[p][i] on P patterns, required outputs OUTV[t][p];
// k gates, at most nb NOT gates. Returns gates (wires: 0..m-1 inputs, m+j gate j) and output wire per output.
int SEEDV = 0;
bool synth(int m, const vector<vector<char>>& IN, const vector<vector<char>>& OUTV, int k, int nb,
           vector<Gate>& res, vector<int>& outw, double tlim) {
    int P = IN.size(), T = OUTV.size();
    CaDiCaL::Solver S; if (SEEDV) { S.set("seed", SEEDV); S.set("phase", SEEDV & 1); } int top = 0; auto nv = [&]() { return ++top; };
    int TR = nv(); S.add(TR); S.add(0);
    vector<vector<int>> val(m + k, vector<int>(P));
    for (int i = 0; i < m; i++) for (int p = 0; p < P; p++) val[i][p] = IN[p][i] ? TR : -TR;
    vector<array<int, 3>> op(k); vector<vector<int>> A(k), B(k);
    int nops = nb > 0 ? 3 : 2;
    for (int j = 0; j < k; j++) {
        int w = m + j;
        for (int o = 0; o < nops; o++) op[j][o] = nv();
        for (int o = 0; o < nops; o++) S.add(op[j][o]); S.add(0);
        for (int o = 0; o < nops; o++) for (int o2 = o + 1; o2 < nops; o2++) { S.add(-op[j][o]); S.add(-op[j][o2]); S.add(0); }
        A[j].resize(w); B[j].resize(w);
        for (int i = 0; i < w; i++) { A[j][i] = nv(); B[j][i] = nv(); }
        for (int i = 0; i < w; i++) S.add(A[j][i]); S.add(0);
        for (int i = 0; i < w; i++) S.add(B[j][i]); S.add(0);
        for (int i = 0; i < w; i++) for (int i2 = i + 1; i2 < w; i2++) { S.add(-A[j][i]); S.add(-A[j][i2]); S.add(0); S.add(-B[j][i]); S.add(-B[j][i2]); S.add(0); }
        for (int i = 0; i < w; i++) {
            for (int i2 = 0; i2 <= i; i2++) for (int o = 0; o < 2; o++) { S.add(-op[j][o]); S.add(-A[j][i]); S.add(-B[j][i2]); S.add(0); }
            if (nops == 3) { S.add(-op[j][2]); S.add(-A[j][i]); S.add(B[j][i]); S.add(0); }
        }
        for (int p = 0; p < P; p++) {
            int v = nv(), va = nv(), vb = nv(); val[w][p] = v;
            for (int i = 0; i < w; i++) {
                S.add(-A[j][i]); S.add(-va); S.add(val[i][p]); S.add(0); S.add(-A[j][i]); S.add(va); S.add(-val[i][p]); S.add(0);
                S.add(-B[j][i]); S.add(-vb); S.add(val[i][p]); S.add(0); S.add(-B[j][i]); S.add(vb); S.add(-val[i][p]); S.add(0);
            }
            S.add(-op[j][0]); S.add(-v); S.add(va); S.add(0); S.add(-op[j][0]); S.add(-v); S.add(vb); S.add(0); S.add(-op[j][0]); S.add(v); S.add(-va); S.add(-vb); S.add(0);
            S.add(-op[j][1]); S.add(v); S.add(-va); S.add(0); S.add(-op[j][1]); S.add(v); S.add(-vb); S.add(0); S.add(-op[j][1]); S.add(-v); S.add(va); S.add(vb); S.add(0);
            if (nops == 3) { S.add(-op[j][2]); S.add(v); S.add(va); S.add(0); S.add(-op[j][2]); S.add(-v); S.add(-va); S.add(0); }
        }
    }
    if (nops == 3 && nb < k) {   // at most nb NOT gates: sequential counter
        vector<int> prev(nb + 2, 0);
        for (int j = 0; j < k; j++) {
            vector<int> cur(nb + 2, 0); for (int c = 1; c <= nb + 1; c++) cur[c] = nv();
            for (int c = 1; c <= nb + 1; c++) {
                if (prev[c]) { S.add(-prev[c]); S.add(cur[c]); S.add(0); }
                if (c == 1) { S.add(-op[j][2]); S.add(cur[1]); S.add(0); }
                else if (prev[c - 1]) { S.add(-op[j][2]); S.add(-prev[c - 1]); S.add(cur[c]); S.add(0); }
            }
            prev = cur;
        }
        S.add(-prev[nb + 1]); S.add(0);
    }
    vector<vector<int>> sel(T, vector<int>(m + k));
    for (int t = 0; t < T; t++) {
        for (int w = 0; w < m + k; w++) sel[t][w] = nv();
        for (int w = 0; w < m + k; w++) S.add(sel[t][w]); S.add(0);
        for (int w = 0; w < m + k; w++) for (int p = 0; p < P; p++) { S.add(-sel[t][w]); S.add(OUTV[t][p] ? val[w][p] : -val[w][p]); S.add(0); }
    }
    // every gate is read by a later gate or is an output (no dead gates in the window)
    for (int j = 0; j < k; j++) { int w = m + j; for (int j2 = j + 1; j2 < k; j2++) { S.add(A[j2][w]); S.add(B[j2][w]); } for (int t = 0; t < T; t++) S.add(sel[t][w]); S.add(0); }
    struct Term : CaDiCaL::Terminator { chrono::steady_clock::time_point end; bool terminate() override { return chrono::steady_clock::now() > end; } } term;
    term.end = chrono::steady_clock::now() + chrono::milliseconds((long)(tlim * 1000)); S.connect_terminator(&term);
    if (S.solve() != 10) return false;
    res.assign(k, {}); outw.assign(T, -1);
    for (int j = 0; j < k; j++) {
        int o = 0; while (S.val(op[j][o]) < 0) o++;
        int a = 0; while (S.val(A[j][a]) < 0) a++;
        int b = 0; while (S.val(B[j][b]) < 0) b++;
        res[j] = {o == 0 ? AND : o == 1 ? OR : NOT, a, b};
    }
    for (int t = 0; t < T; t++) { int w = 0; while (S.val(sel[t][w]) < 0) w++; outw[t] = w; }
    return true;
}
int WMAX = 7, KIN = 7; mt19937 rng(1);
// one pass over windows; accepts the first replacement that is smaller (or, with plateau, equal and different)
bool pass(vector<Gate>& G, int& out, bool plateau) {
    bool improved = false;
        int s = G.size();
        // windows: for each root gate, grow by adding fan-in gates (random order) up to WMAX gates / KIN inputs
        vector<int> roots(s); iota(roots.begin(), roots.end(), 0); shuffle(roots.begin(), roots.end(), rng);
        for (int root : roots) {
            if (improved) break;
            for (int size = 2; size <= WMAX && !improved; size++) {
                set<int> W = {root};
                for (int tries = 0; tries < 50 && (int)W.size() < size; tries++) {
                    vector<int> cand;
                    for (int j : W) for (int w : {G[j].a, G[j].b}) if (w >= n && !W.count(w - n)) cand.push_back(w - n);
                    if (cand.empty()) break;
                    W.insert(cand[rng() % cand.size()]);
                }
                if ((int)W.size() < size) break;
                // window inputs: wires read by W from outside; outputs: W gates read outside W or the circuit output
                set<int> ins; for (int j : W) for (int w : {G[j].a, G[j].b}) if (w < n || !W.count(w - n)) ins.insert(w);
                if ((int)ins.size() > KIN) continue;
                vector<int> outs;
                for (int j : W) { bool ext = (n + j == out); for (int j2 = 0; j2 < s && !ext; j2++) if (!W.count(j2) && (G[j2].a == n + j || G[j2].b == n + j)) ext = true; if (ext) outs.push_back(j); }
                int notsIn = 0; for (int j : W) notsIn += G[j].op == NOT;
                int nb = min(notsIn + (MAXNOT - notCount(G)), MAXNOT);
                // patterns that occur
                auto v = simulate(G); vector<int> inv(ins.begin(), ins.end());
                map<vector<char>, vector<char>> pat; bool clash = false;
                for (int r = 0; r < R && !clash; r++) {
                    vector<char> p(inv.size()), q(outs.size());
                    for (size_t i = 0; i < inv.size(); i++) p[i] = (v[inv[i]][r / RW] >> (r % RW)) & 1;
                    for (size_t t = 0; t < outs.size(); t++) q[t] = (v[n + outs[t]][r / RW] >> (r % RW)) & 1;
                    auto it = pat.find(p); if (it == pat.end()) pat[p] = q; else if (it->second != q) clash = true;
                }
                if (clash) continue;
                vector<vector<char>> IN, OV(outs.size());
                for (auto& [p, q] : pat) { IN.push_back(p); for (size_t t = 0; t < outs.size(); t++) OV[t].push_back(q[t]); }
                int kmin = plateau ? (int)W.size() : 0, kmax = plateau ? (int)W.size() : (int)W.size() - 1;
                for (int k = kmin; k <= kmax; k++) {
                    vector<Gate> res; vector<int> ow;
                    if (!synth(inv.size(), IN, OV, k, nb, res, ow, 20.0)) continue;
                    // splice: new wire ids appended after all old wires, then topologically renumber
                    int base = n + s; vector<Gate> all = G; vector<int> mapw(inv.size() + k);
                    for (size_t i = 0; i < inv.size(); i++) mapw[i] = inv[i];
                    for (int j = 0; j < k; j++) mapw[inv.size() + j] = base + j;
                    vector<Gate> nodes(G); for (int j = 0; j < k; j++) nodes.push_back({res[j].op, mapw[res[j].a], mapw[res[j].b]});
                    map<int, int> redirect; for (size_t t = 0; t < outs.size(); t++) redirect[n + outs[t]] = mapw[ow[t]];
                    auto rd = [&](int w) { auto it = redirect.find(w); return it == redirect.end() ? w : it->second; };
                    for (int j = 0; j < s; j++) if (!W.count(j)) { nodes[j].a = rd(nodes[j].a); nodes[j].b = rd(nodes[j].b); }
                    int nout = rd(out);
                    // topological order over node ids n..n+s+k-1, dropping the old window gates
                    int tot = s + k; vector<int> indeg(tot, 0); vector<vector<int>> users(n + tot);
                    vector<char> alive(tot, 1); for (int j : W) alive[j] = 0;
                    for (int j = 0; j < tot; j++) if (alive[j]) for (int w : {nodes[j].a, nodes[j].b}) if (w >= n) { indeg[j]++; users[w].push_back(j); }
                    // a NOT reads a twice in this representation: count correctly
                    vector<int> order, q; for (int j = 0; j < tot; j++) if (alive[j] && indeg[j] == 0) q.push_back(j);
                    while (!q.empty()) { int j = q.back(); q.pop_back(); order.push_back(j); for (int u : users[n + j]) if (--indeg[u] == 0) q.push_back(u); }
                    int nalive = 0; for (int j = 0; j < tot; j++) nalive += alive[j];
                    if ((int)order.size() != nalive) break;   // a cycle: give up this window
                    vector<int> id(n + tot); for (int i = 0; i < n; i++) id[i] = i;
                    vector<Gate> H; for (int j : order) { id[n + j] = n + H.size(); H.push_back(nodes[j]); }
                    for (auto& g : H) { g.a = id[g.a]; g.b = id[g.b]; }
                    nout = id[nout]; prune(H, nout);
                    bool changed = H.size() != G.size() || [&]{ for (size_t q = 0; q < H.size(); q++) if (H[q].op != G[q].op || H[q].a != G[q].a || H[q].b != G[q].b) return true; return false; }();
                    if ((H.size() < G.size() || (plateau && H.size() == G.size() && changed)) && notCount(H) <= MAXNOT && correct(H, nout)) {
                        fprintf(stderr, "round %d: window of %zu gates (%zu in, %zu out) -> %d gates; circuit %zu -> %zu\n",
                                0, W.size(), inv.size(), outs.size(), k, G.size(), H.size());
                        G = H; out = nout; improved = true;
                    }
                    break;
                }
            }
        }
    return improved;
}
int main(int argc, char** argv) {
    ifstream sp(argv[1]); sp >> n >> R; X.assign(R, vector<char>(n)); Y.assign(R, 0);
    for (int r = 0; r < R; r++) { string bits; int t; sp >> bits >> t; for (int i = 0; i < n; i++) X[r][i] = bits[i] == '1'; Y[r] = t; }
    ifstream ci(argv[2]); int s, out; ci >> s >> out; vector<Gate> G(s);
    for (auto& g : G) { string o; ci >> o >> g.a >> g.b; g.op = o == "and" ? AND : o == "or" ? OR : NOT; if (g.op == NOT) g.b = g.a; }
    MAXNOT = atoi(argv[3]); if (argc > 4) WMAX = atoi(argv[4]); if (argc > 5) KIN = atoi(argv[5]);
    rng.seed(argc > 6 ? atoi(argv[6]) : 1); int ITER = argc > 7 ? atoi(argv[7]) : 0;
    if (!correct(G, out)) { fprintf(stderr, "input circuit is not correct\n"); return 1; }
    prune(G, out);
    fprintf(stderr, "start: %zu gates, %d NOT\n", G.size(), notCount(G));
    vector<Gate> bestG = G; int bestOut = out;
    for (int it = 0; it <= ITER; it++) {
        SEEDV = 0;
        while (pass(G, out, false)) {}
        if (G.size() < bestG.size()) { bestG = G; bestOut = out; fprintf(stderr, "iter %d: best %zu gates\n", it, bestG.size()); fflush(stderr); }
        if (G.size() > bestG.size() + 1) { G = bestG; out = bestOut; }
        for (int mv = 0; mv < 8; mv++) { SEEDV = 1 + rng() % 1000000; pass(G, out, true); }
    }
    G = bestG; out = bestOut;
    printf("%zu %d\n", G.size(), out);
    for (auto& g : G) printf("%s %d %d\n", g.op == AND ? "and" : g.op == OR ? "or" : "not", g.a, g.b);
    fprintf(stderr, "final: %zu gates, %d NOT, correct %d\n", G.size(), notCount(G), (int)correct(G, out));
}
