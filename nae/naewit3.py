"""Witness blocks for every valid 8-set S (nae5 output), by transport from the 6 class representatives.
A witness is 3 blocks (var v, clause indices) whose occurrences move to fresh vars 5,6,7; it is checked
directly on S: blocks disjoint, every var keeps an occurrence, and all 8 flip variants cover all 16 classes.
usage: naewit3.py TAB LIST OUT"""
import itertools, re, sys
sys.path.insert(0, '.')
tab, lst, out = sys.argv[1], sys.argv[2], sys.argv[3]
cls = {}
for line in open(tab):
    m = re.match(r'clause (\d+): (.*)', line)
    if m:
        cls[int(m.group(1))] = tuple((int(t[1:]), 1 if t[0] == '-' else 0) for t in m.group(2).split())
NC = len(cls)
def cc(c):
    c = tuple(sorted(c)); s0 = c[0][1]
    return tuple((v, s ^ s0) for v, s in c)
idx = {cls[i]: i for i in cls}
def mask(c):
    m = 0
    for a in range(16):
        if len({((a >> v) & 1) ^ s for v, s in c}) == 1: m |= 1 << a
    return m
K = [mask(cls[i]) for i in range(NC)]
def flip(i, v): return idx[cc(tuple((u, s ^ (u == v)) for u, s in cls[i]))]

def check(S, T):
    occ = [(i, v) for i in S for v, _ in cls[i]]
    for v in range(5):
        tot = sum(1 for (i, u) in occ if u == v)
        sp = [o for (u, sub) in T if u == v for o in sub]
        if len(sp) != len(set(sp)) or tot - len(sp) < 1: return False
        if any((o, v) not in occ for o in sp): return False
    for U in range(8):
        cov = 0
        for i in S:
            j = i
            for k in range(3):
                if U >> k & 1 and i in T[k][1]: j = flip(j, T[k][0])
            cov |= K[j]
        if cov != 0xFFFF: return False
    return True

def nae_unsat(F, nv):
    for a in range(1 << (nv - 1)):
        if all(len({((a >> v) & 1) ^ s for v, s in c}) > 1 for c in F): return False
    return True
def partitions(l):
    if not l: yield []; return
    for p in partitions(l[1:]):
        for i in range(len(p)): yield p[:i] + [[l[0]] + p[i]] + p[i + 1:]
        yield [[l[0]]] + p
def rep_witness(S):
    """blocks from a full split of S into 8 vars that stays unsat"""
    occ = {}
    for i in S:
        for v, _ in cls[i]: occ.setdefault(v, []).append(i)
    vs = sorted(occ)
    for choice in itertools.product(*[[p for p in partitions(occ[v]) if len(p) <= 4] for v in vs]):
        if sum(len(p) - 1 for p in choice) != 3: continue
        T = []
        for v, p in zip(vs, choice):
            p = sorted(p, key=len, reverse=True)      # the largest block keeps the original var
            T += [(v, tuple(sorted(b))) for b in p[1:]]
        if check(S, T): return T
    return None

def apply(S, perm, fl):
    return tuple(sorted(idx[cc(tuple((perm[v], s ^ (fl >> v & 1)) for v, s in cls[i]))] for i in S))

sets = [tuple(int(x) for x in l.split()) for l in open(lst)]
reps = {}
res = []
for S in sets:
    hit = None
    for R, (TR) in reps.items():
        for perm in itertools.permutations(range(5)):
            for fl in range(32):
                if apply(S, perm, fl) == R: hit = (R, perm, fl); break
            if hit: break
        if hit: break
    if hit is None:
        T = rep_witness(S)
        if T is None: print('NO WITNESS', S); sys.exit(1)
        reps[S] = T; res.append((S, T)); print('new class rep', S, T, flush=True); continue
    R, perm, fl = hit
    inv = {perm[v]: v for v in range(5)}
    # clause i of S maps to clause apply([i]) of R; pull R's blocks back to S
    fwd = {i: apply((i,), perm, fl)[0] for i in S}
    back = {fwd[i]: i for i in S}
    T = [(inv[v], tuple(sorted(back[j] for j in sub))) for v, sub in reps[R]]
    if not check(S, T):
        T = rep_witness(S)
        if T is None: print('NO WITNESS', S); sys.exit(1)
    res.append((S, T))
assert all(check(S, T) for S, T in res)
with open(out, 'w') as f:
    for S, T in res: f.write(' '.join(map(str, S)) + ' | ' + ' '.join('%d:%s' % (v, ','.join(map(str, sub))) for v, sub in T) + '\n')
print('classes', len(reps), 'sets', len(res), 'all witnesses verified')
