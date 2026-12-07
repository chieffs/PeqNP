"""Enumerate minimal NAE-unsat formulas: 5 vars, 8 clauses of 2-3 literals (distinct vars), all vars used,
up to the NAE clause symmetry (a clause equals its all-flipped twin). For each, test whether some split of
variable occurrences into 8 variables (3 extra) keeps it NAE-unsat. Prints counts and any formula with no fold."""
import itertools, sys
N, M = 5, 8
# canonical clauses: tuple of (var, sign) sorted by var, first sign 0
cls = []
for k in (2, 3):
    for vs in itertools.combinations(range(N), k):
        for sg in itertools.product((0, 1), repeat=k - 1):
            cls.append(tuple(zip(vs, (0,) + sg)))
def kill(c):   # assignments (bits) where clause is all-equal
    m = 0
    for a in range(1 << N):
        vals = {((a >> v) & 1) ^ s for v, s in c}
        if len(vals) == 1: m |= 1 << a
    return m
K = [kill(c) for c in cls]
FULL = (1 << (1 << N)) - 1
res = []
def rec(start, chosen, cover):
    if len(chosen) == M:
        if cover != FULL: return
        # minimal: each clause has a private killed assignment
        for i in chosen:
            o = 0
            for j in chosen:
                if j != i: o |= K[j]
            if K[i] & ~o == 0: return
        used = set(v for i in chosen for v, _ in cls[i])
        if len(used) == N: res.append(tuple(chosen))
        return
    # prune: need remaining clauses to cover; simple bound skip
    for i in range(start, len(cls)):
        rec(i + 1, chosen + [i], cover | K[i])
rec(0, [], 0)
print('minimal formulas (labelled):', len(res), flush=True)
# isomorphism reduction: permute vars, flip vars
def canon_clause(c):
    c = tuple(sorted(c))
    s0 = c[0][1]
    return tuple((v, s ^ s0) for v, s in c)
def canon(F):
    best = None
    for p in itertools.permutations(range(N)):
        for fl in range(1 << N):
            G = tuple(sorted(canon_clause([(p[v], s ^ ((fl >> v) & 1)) for v, s in cls[i]]) for i in F))
            if best is None or G < best: best = G
    return best
reps = sorted({canon(F) for F in res})
print('up to isomorphism:', len(reps), flush=True)
def unsat(F, nv):
    for a in range(1 << nv):
        if all(len({((a >> v) & 1) ^ s for v, s in c}) > 1 for c in F): return False
    return True
def has_fold(F):
    occ = {}   # var -> list of (clause idx, pos)
    for ci, c in enumerate(F):
        for pi, (v, s) in enumerate(c): occ.setdefault(v, []).append((ci, pi))
    # choose for each var a set partition of its occurrences; total blocks = 8
    def partitions(lst):
        if not lst: yield []; return
        first, rest = lst[0], lst[1:]
        for p in partitions(rest):
            for i in range(len(p)):
                yield p[:i] + [[first] + p[i]] + p[i + 1:]
            yield [[first]] + p
    vars_ = sorted(occ)
    parts = {v: list(partitions(occ[v])) for v in vars_}
    def go(i, extra, assign, nv):
        if i == len(vars_):
            if extra != 0: return None
            G = [[None] * len(c) for c in F]
            for (ci, pi), nvid in assign.items(): G[ci][pi] = (nvid, F[ci][pi][1])
            return G if unsat(G, nv) else None
        v = vars_[i]
        for p in parts[v]:
            e = len(p) - 1
            if e > extra: continue
            a2 = dict(assign)
            for b, blk in enumerate(p):
                for o in blk: a2[o] = nv + b
            r = go(i + 1, extra - e, a2, nv + len(p))
            if r: return r
        return None
    return go(0, M - N, {}, 0)
nofold = 0
for F in reps:
    w = has_fold(F)
    if w is None:
        nofold += 1; print('NO FOLD:', F, flush=True)
print('formulas without a fold:', nofold, 'of', len(reps))
