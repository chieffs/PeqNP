"""Enumerate fold-candidate configurations with m=15,16 satisfying the derived constraints and test 2-colourability.
Instances: (row s, copy c, var v). Non-dup vars unsplit. Dup var v: its instances partitioned into blocks such that
each block has >= 2 instances (degree), each block is 'mixed' (some dup type with some but not all copies in the
block), and sum over vars (blocks - 1) = m - 12."""
import itertools, sys
E = [(0,1,2),(1,3,4),(2,4,5),(4,6,7),(6,8,9),(1,9,10),(11,3,10),(11,1,6),(3,2,7),(2,6,10),(1,8,7),(3,5,9),(11,2,9),(0,4,10)]
def partitions(l):
    if not l: yield []; return
    for p in partitions(l[1:]):
        for i in range(len(p)): yield p[:i] + [[l[0]] + p[i]] + p[i + 1:]
        yield [[l[0]]] + p
def configs(mult):
    m = sum(mult)
    rows = [(s, c) for s in range(14) for c in range(mult[s])]
    dupvars = sorted({v for s in range(14) if mult[s] > 1 for v in E[s]})
    opts = {}
    for v in dupvars:
        inst = [(s, c) for (s, c) in rows if v in E[s]]
        o = []
        for P in partitions(inst):
            if len(P) == 1: o.append(P); continue
            okp = True
            for B in P:
                if len(B) < 2: okp = False; break
                mixed = any(mult[s] > 1 and 0 < sum(1 for (s2, c) in B if s2 == s) < mult[s] for s in range(14) if v in E[s])
                if not mixed: okp = False; break
            if okp: o.append(P)
        opts[v] = o
    for choice in itertools.product(*[opts[v] for v in dupvars]):
        if sum(len(P) - 1 for P in choice) != m - 12: continue
        yield rows, dict(zip(dupvars, choice))
def colourable(rows, ch):
    # fold vars: non-dup var v -> ('u', v); dup var v block i -> ('b', v, i)
    var_of = {}
    for (s, c) in rows:
        for v in E[s]:
            if v in ch:
                for i, B in enumerate(ch[v]):
                    if (s, c) in B: var_of[(s, c, v)] = ('b', v, i)
            else: var_of[(s, c, v)] = ('u', v)
    vs = sorted(set(var_of.values()))
    idx = {x: i for i, x in enumerate(vs)}
    R = [tuple(idx[var_of[(s, c, v)]] for v in E[s]) for (s, c) in rows]
    n = len(vs)
    for a in range(1 << (n - 1)):
        if all(len({(a >> x) & 1 for x in e}) > 1 for e in R): return True, n
    return False, n
for m in (15, 16):
    tot = bad = 0
    for mult in itertools.product(*[range(1, 4)] * 0): pass
    mults = []
    for extra in itertools.combinations_with_replacement(range(14), m - 14):
        mult = [1] * 14
        for s in extra: mult[s] += 1
        mults.append(mult)
    for mult in mults:
        for rows, ch in configs(mult):
            ok, n = colourable(rows, ch)
            assert n == m
            tot += 1
            if not ok:
                bad += 1
                if bad <= 3: print('UNCOLOURABLE m=%d' % m, mult, ch)
    print('m=%d valid configs %d uncolourable %d' % (m, tot, bad), flush=True)
