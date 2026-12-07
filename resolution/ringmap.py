"""Search a vertex map sigma from a ring cell (k,m,s,t) onto a base cell (K,M,0,1) that satisfies the
hypothesis of the merged `reduce` lemma: every clause of the big set either maps to a tautology or
contains (after mapping) some clause of the base set.  usage: ringmap.py k m s t K M"""
import sys, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def ring(k, m):
    N = []
    for v in range(k * m):
        l = [(v // m) * m + (v % m + 1) % m]
        if (v % m) % 2 == 0 and v // m + 1 < k: l.append(v + m)
        if (v % m) % 2 == 1 and 1 <= v // m: l.append(v - m)
        N.append(l)
    return N

def search(k, m, s, t, K, M, bs=0, bt=1):
    G, B = ring(k, m), ring(K, M)
    n, nb = len(G), len(B)
    top = [0]
    def new():
        top[0] += 1; return top[0]
    x = [[new() for b in range(nb)] for v in range(n)]
    cl = []
    import os
    layer = os.environ.get('LAYER')   # restrict sigma(r,p) to base ring min(r, K-1) (+- LAYER)
    for v in range(n):
        if layer is not None:
            r = v // m; R = min(r, K - 1); d = int(layer)
            for b in range(nb):
                if abs(b // M - R) > d: cl.append([-x[v][b]])
        cl.append(x[v])
        enc = CardEnc.atmost(x[v], 1, top_id=top[0], encoding=EncType.seqcounter)
        cl += enc.clauses; top[0] = max(top[0], enc.nv)
    cl.append([x[s][bs]]); cl.append([x[t][bt]])
    # helper: e[v][b] <-> exists y in N(v): sigma y = b
    e = {}
    def ex(v, b):
        if (v, b) not in e:
            z = new(); e[v, b] = z
            ys = [x[y][b] for y in G[v]]
            cl.append([-z] + ys)
            for l in ys: cl.append([-l, z])
        return e[v, b]
    for v in range(n):
        for b in range(nb):
            cov = new()   # N_B(b) subset of sigma(N(v))
            for zb in B[b]: cl.append([-cov, ex(v, zb)])
            same = ex(v, b)
            ok1 = [cov, same, ex(v, bs)] if b != bt else None
            ok2 = [cov, same, ex(v, bt)] if b != bs else None
            if ok1: cl.append([-x[v][b]] + ok1)
            if ok2: cl.append([-x[v][b]] + ok2)
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        if not S.solve(): return None
        mdl = set(l for l in S.get_model() if l > 0)
    return [next(b for b in range(nb) if x[v][b] in mdl) for v in range(n)]

def verify(k, m, s, t, K, M, sig, bs=0, bt=1):
    G, B = ring(k, m), ring(K, M)
    Fb = [((s, True),), ((t, False),)] + [tuple([(v, False)] + [(y, True) for y in G[v]]) for v in range(len(G))] + [tuple([(v, True)] + [(y, False) for y in G[v]]) for v in range(len(G))]
    Fs = [frozenset([(bs, True)]), frozenset([(bt, False)])] + [frozenset([(v, False)] + [(y, True) for y in B[v]]) for v in range(len(B))] + [frozenset([(v, True)] + [(y, False) for y in B[v]]) for v in range(len(B))]
    for C in Fb:
        im = frozenset((sig[a], p) for a, p in C)
        if any((a, True) in im and (a, False) in im for a, _ in im): continue
        if not any(D <= im for D in Fs): return False
    return True

if __name__ == '__main__':
    k, m, s, t, K, M = map(int, sys.argv[1:7])
    sig = search(k, m, s, t, K, M)
    if sig is None: print('UNSAT: no such map'); sys.exit(1)
    print('map found, verify:', verify(k, m, s, t, K, M, sig))
    print(sig)
