"""For every valid 8-set S of canonical NAE clauses (nae5 output), find a triple of single occurrences
(clause index, var) to split into fresh vars 5,6,7 such that all 8 sign-flip variants are NAE-unsat and every
original var keeps an unsplit occurrence.  Also counts enumeration nodes of the ordered search.
usage: naewit.py TAB LIST OUT"""
import itertools, re, sys

tab, lst, out = sys.argv[1], sys.argv[2], sys.argv[3]
cls = {}
for line in open(tab):
    m = re.match(r'clause (\d+): (.*)', line)
    if m:
        cls[int(m.group(1))] = tuple((int(t[1:]), 1 if t[0] == '-' else 0) for t in m.group(2).split())
NC = len(cls)
def mask(c):   # over 16 classes: assignments of vars 0..4 with var 4 = 0 (NAE is flip-invariant)
    m = 0
    for a in range(16):
        if len({((a >> v) & 1) ^ s for v, s in c}) == 1: m |= 1 << a
    return m
def cc(c):
    c = tuple(sorted(c)); s0 = c[0][1]
    return tuple((v, s ^ s0) for v, s in c)
idx = {cls[i]: i for i in cls}
K = [mask(cls[i]) for i in range(NC)]
def flip(i, v):
    return idx[cc(tuple((u, s ^ (u == v)) for u, s in cls[i]))]
sets = [tuple(int(x) for x in l.split()) for l in open(lst)]
res = []
for S in sets:
    occ = [(i, v) for i in S for v, _ in cls[i]]
    found = None
    for T in itertools.combinations(occ, 3):
        ok = True
        for v in range(5):   # every var keeps an unsplit occurrence
            if sum(1 for (i, u) in occ if u == v) - sum(1 for (i, u) in T if u == v) < 1: ok = False; break
        if not ok: continue
        for U in range(8):
            cov = 0
            for i in S:
                j = i
                for k in range(3):
                    if U >> k & 1 and T[k][0] == i: j = flip(j, T[k][1])
                cov |= K[j]
            if cov != 0xFFFF: ok = False; break
        if ok: found = T; break
    if found is None: print('NO TRIPLE', S); sys.exit(1)
    res.append((S, found))
with open(out, 'w') as f:
    for S, T in res: f.write(' '.join(map(str, S)) + ' | ' + ' '.join('%d,%d' % t for t in T) + '\n')
print('all', len(res), 'sets have a single-occurrence triple')
# node count of the ordered enumeration (with the 'adds a new class' prune), with and without a reachability prune
nodes = [0, 0]
suf = [0] * (NC + 1)
for i in range(NC - 1, -1, -1): suf[i] = suf[i + 1] | K[i]
def rec(d, start, cov, prune):
    nodes[prune] += 1
    if d == 8: return
    for i in range(start, NC - (8 - d) + 1):
        if not (K[i] & ~cov): continue
        if prune and (cov | suf[i]) != 0xFFFF: break
        rec(d + 1, i + 1, cov | K[i], prune)
rec(0, 0, 0, 0); rec(0, 0, 0, 1)
print('nodes plain', nodes[0], 'with reach prune', nodes[1])
