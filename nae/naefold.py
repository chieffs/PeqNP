"""Read nae5 output (clause table on stderr file, formulas as index tuples), reduce up to variable permutation
and per-variable sign flip, and test each class for a fold: a split of variable occurrences into exactly 8
variables (literal positions kept) that is still NAE-unsatisfiable.  usage: naefold.py TAB LIST"""
import itertools, re, sys

tab, lst = sys.argv[1], sys.argv[2]
cls = {}
for line in open(tab):
    m = re.match(r'clause (\d+): (.*)', line)
    if m:
        cls[int(m.group(1))] = tuple((int(t[1:]), 1 if t[0] == '-' else 0) for t in m.group(2).split())
forms = [tuple(cls[int(x)] for x in l.split()) for l in open(lst)]
N, M = 5, 8

def cc(c):   # canonical NAE clause: sorted by var, first sign 0 (clause == its flipped twin)
    c = tuple(sorted(c)); s0 = c[0][1]
    return tuple((v, s ^ s0) for v, s in c)

def canon(F):
    best = None
    for p in itertools.permutations(range(N)):
        for fl in range(1 << N):
            G = tuple(sorted(cc([(p[v], s ^ ((fl >> v) & 1)) for v, s in c]) for c in F))
            if best is None or G < best: best = G
    return best

def nae_unsat(F, nv):
    for a in range(1 << (nv - 1)):          # NAE is flip-invariant: fix the top variable to 0
        if all(len({((a >> v) & 1) ^ s for v, s in c}) > 1 for c in F): return False
    return True

def partitions(lst):
    if not lst: yield []; return
    first, rest = lst[0], lst[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def find_fold(F):
    occ = {}
    for ci, c in enumerate(F):
        for pi, (v, s) in enumerate(c): occ.setdefault(v, []).append((ci, pi))
    vs = sorted(occ)
    parts = {v: [p for p in partitions(occ[v]) if len(p) <= 1 + M - N] for v in vs}
    def go(i, extra, assign, nv):
        if i == len(vs):
            if extra: return None
            G = [[None] * len(c) for c in F]
            for (ci, pi), nid in assign.items(): G[ci][pi] = (nid, F[ci][pi][1])
            return (G, nv) if nae_unsat(G, nv) else None
        for p in parts[vs[i]]:
            e = len(p) - 1
            if e > extra: continue
            a2 = dict(assign)
            for b, blk in enumerate(p):
                for o in blk: a2[o] = nv + b
            r = go(i + 1, extra - e, a2, nv + len(p))
            if r: return r
        return None
    return go(0, M - N, {}, 0)

assert all(nae_unsat(F, N) for F in forms)
reps = sorted({canon(F) for F in forms})
print('labelled', len(forms), 'classes', len(reps), flush=True)
bad = 0
for F in reps:
    r = find_fold(F)
    if r is None:
        bad += 1; print('NO FOLD', F, flush=True)
    else:
        print('fold', F, '->', r[0], flush=True)
print('classes without a fold:', bad, 'of', len(reps))
