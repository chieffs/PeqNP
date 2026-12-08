// Largest fooling set of the zeros of the 31x31 table: zeros (x1,l1), (x2,l2) are "fooled" (can never lie in one
// all-0 rectangle) iff x1 is on l2 or x2 is on l1. A fooling set of size f forces every cover to use >= f
// rectangles. Exact maximum clique by branch and bound with a greedy-colouring bound (bitsets).
// usage: fooling [target]   (stops early once a clique of size target is found)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const u64 ROWS[31] = {1141899472ULL,136315297ULL,272630594ULL,545261188ULL,1090522376ULL,33561105ULL,67122210ULL,134244420ULL,268488840ULL,536977680ULL,1073955360ULL,427073ULL,854146ULL,1708292ULL,3416584ULL,6833168ULL,13666336ULL,27332672ULL,54665344ULL,109330688ULL,218661376ULL,437322752ULL,874645504ULL,1749291008ULL,1351098369ULL,554713091ULL,1109426182ULL,71368717ULL,142737434ULL,285474868ULL,570949736ULL};
const int N = 31, W = 13;
typedef array<u64, W> BS;
int V; vector<pair<int,int>> Z; vector<BS> adj; int best = 0, target = 1 << 30; vector<int> bestSet, cur; long nodes = 0;
static inline int pc(const BS& b) { int c = 0; for (auto x : b) c += __builtin_popcountll(x); return c; }
void expand(BS P) {
    nodes++;
    // greedy colouring of P to order vertices and bound
    vector<int> order, col; BS U = P; int c = 0;
    while (pc(U)) { c++; BS Q = U;
        while (pc(Q)) { int w = 0; while (!Q[w]) w++; int v = w * 64 + __builtin_ctzll(Q[w]);
            Q[w] &= Q[w] - 1; U[v / 64] &= ~(1ULL << (v % 64));
            for (int k = 0; k < W; k++) Q[k] &= ~adj[v][k];
            order.push_back(v); col.push_back(c); } }
    for (int i = order.size() - 1; i >= 0; i--) {
        if ((int)cur.size() + col[i] <= best) return;
        int v = order[i];
        cur.push_back(v);
        BS NP; for (int k = 0; k < W; k++) NP[k] = P[k] & adj[v][k];
        if (pc(NP) == 0) { if ((int)cur.size() > best) { best = cur.size(); bestSet = cur;
                fprintf(stderr, "clique %d (nodes %ld)\n", best, nodes); if (best >= target) { cur.pop_back(); return; } } }
        else expand(NP);
        if (best >= target) { cur.pop_back(); return; }
        cur.pop_back(); P[v / 64] &= ~(1ULL << (v % 64));
    }
}
int main(int argc, char** argv) {
    if (argc > 1) target = atoi(argv[1]);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (!((ROWS[i] >> j) & 1)) Z.push_back({i, j});
    V = Z.size(); adj.assign(V, BS{});
    auto on = [](int x, int l) { return (ROWS[x] >> l) & 1; };
    for (int a = 0; a < V; a++) for (int b = 0; b < V; b++)
        if (a != b && (on(Z[a].first, Z[b].second) || on(Z[b].first, Z[a].second))) adj[a][b / 64] |= 1ULL << (b % 64);
    // symmetry: the group is transitive on zeros, so the first vertex may be fixed to zero 0
    BS P{}; for (int b = 0; b < V; b++) if (adj[0][b / 64] >> (b % 64) & 1) P[b / 64] |= 1ULL << (b % 64);
    cur.push_back(0); expand(P); cur.pop_back();
    printf("max fooling set %d (nodes %ld):", best, nodes);
    for (int v : bestSet) printf(" (%d,%d)", Z[v].first, Z[v].second);
    printf("\n");
}
