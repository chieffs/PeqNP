"""Tables and the witness list for the L-lib-26128 proof, simulating the Lean search exactly.
Clauses: canonical index i < 60 in nae5 order. K(i): 32-bit mask over assignments a < 32 (bit v of a = var v)
where clause i is all-equal. VM(i): 5-bit var mask. FT(i, v): index after flipping var v (i if v absent).
Symmetry for j: perm p (p[v] = image of var v), flip mask f; acting on a literal l: 2*p[l/2] + (l%2 ^ f>>(l/2)&1);
sends clause j to clause 0 (2-literal) or 20 (3-literal).
Search (Lean `search`): state ch (chosen, newest first). If no uncovered a < 32: leaf; if len(ch) == 8 consume a
witness. Else if len(ch) == 8: ok. Else a0 = lowest uncovered; for i = 0..59 ascending: if K(i) has a0 and
privOK(i :: ch): recurse.
Witness (packed): for k = 0, 1, 2: v_k (3 bits) and an 8-bit mask of positions in the leaf list ch; packed as
sum over k of (v_k + 8 * pos_k) << (11 k).
usage: gen26128.py TAB WITNESSES OUTDIR"""
import itertools, re, sys

tab, witf, outd = sys.argv[1], sys.argv[2], sys.argv[3]
cls = []
for line in open(tab):
    m = re.match(r'clause (\d+): (.*)', line)
    if m: cls.append(tuple((int(t[1:]), 1 if t[0] == '-' else 0) for t in m.group(2).split()))
NC = len(cls); assert NC == 60
def cc(c):
    c = tuple(sorted(c)); s0 = c[0][1]; return tuple((v, s ^ s0) for v, s in c)
idx = {c: i for i, c in enumerate(cls)}
def kmask(c):
    m = 0
    for a in range(32):
        if len({((a >> v) & 1) ^ s for v, s in c}) == 1: m |= 1 << a
    return m
K = [kmask(c) for c in cls]
assert len(set(K)) == 60
VM = [sum(1 << v for v, _ in c) for c in cls]
FT = [[idx[cc(tuple((u, s ^ (u == v)) for u, s in cls[i]))] if VM[i] >> v & 1 else i for v in range(5)] for i in range(NC)]
FULL = (1 << 32) - 1

def act(p, f, i):
    return idx[cc(tuple((p[v], s ^ (f >> v & 1)) for v, s in cls[i]))]
SYM = []
for j in range(NC):
    tgt = 0 if len(cls[j]) == 2 else 20
    for p in itertools.permutations(range(5)):
        hit = None
        for f in range(32):
            if act(p, f, j) == tgt: hit = (p, f); break
        if hit: break
    p, f = hit
    pinv = [p.index(v) for v in range(5)]
    SYM.append((p, f, pinv))
def pack_sym(p, f, pinv):
    return sum(p[v] << (3 * v) for v in range(5)) + (f << 15) + sum(pinv[v] << (20 + 3 * v) for v in range(5))
SYMP = [pack_sym(*s) for s in SYM]

# witnesses keyed by sorted set: blocks (v, mask over positions of the sorted set)
wit = {}
for line in open(witf):
    a, b = line.split('|')
    S = tuple(int(x) for x in a.split())
    blocks = [(int(t.split(':')[0]), int(t.split(':')[1])) for t in b.split()]
    wit[S] = [(v, frozenset(S[p] for p in range(8) if m >> p & 1)) for v, m in blocks]

def orK(l):
    r = 0
    for x in l: r |= K[x]
    return r
def privOK(l):
    for t in range(len(l)):
        rest = orK(l[:t] + l[t + 1:])
        if K[l[t]] & ~rest & FULL == 0: return False
    return True
def vf(x, U, W):
    y = x
    for k in range(3):
        v, B = W[k]
        if U >> k & 1 and x in B: y = FT[y][v]
    return y
def good(L, W):
    """Lean's checkW on the leaf list L with canonical blocks W"""
    for k in range(3):
        v, B = W[k]
        if not v < 5: return False
        if not any(x in B for x in L): return False
        if not all(VM[x] >> v & 1 for x in L if x in B): return False
    for k in range(3):
        for k2 in range(k + 1, 3):
            if W[k][0] == W[k2][0] and any(x in W[k][1] and x in W[k2][1] for x in L): return False
    for v in range(5):
        if not any(VM[x] >> v & 1 and all(not (W[k][0] == v and x in W[k][1]) for k in range(3)) for x in L): return False
    for U in range(8):
        cov = 0
        for x in L: cov |= K[vf(x, U, W)]
        if cov != FULL: return False
    return True

out = []
nodes = [0]
def search(ch):
    nodes[0] += 1
    c1 = orK(ch)
    if c1 == FULL:
        if len(ch) == 8:
            S = tuple(sorted(ch))
            W = wit[S]
            assert good(ch, W), (ch, W)
            packed = 0
            for k, (v, B) in enumerate(W):
                pos = sum(1 << t for t in range(8) if ch[t] in B)
                packed += (v + 8 * pos) << (11 * k)
            out.append(packed)
        return
    if len(ch) == 8: return
    a0 = next(a for a in range(32) if not c1 >> a & 1)
    for i in range(NC):
        if K[i] >> a0 & 1 and privOK([i] + ch): search([i] + ch)
for start in (0, 20):
    search([start])
print('nodes', nodes[0], 'witnesses', len(out))
KT = sum(K[i] << (32 * i) for i in range(NC))
VMT = sum(VM[i] << (5 * i) for i in range(NC))
FTT = sum(FT[i][v] << (6 * (5 * i + v)) for i in range(NC) for v in range(5))
SYMT = sum(SYMP[i] << (40 * i) for i in range(NC))
open(outd + '/t_KT.txt', 'w').write(str(KT))
open(outd + '/t_VMT.txt', 'w').write(str(VMT))
open(outd + '/t_FTT.txt', 'w').write(str(FTT))
open(outd + '/t_SYMT.txt', 'w').write(str(SYMT))
open(outd + '/t_W0.txt', 'w').write(', '.join(map(str, out[:sum(1 for _ in [])])))
# split the witness list by start clause for two separate kernel checks
cnt0 = []
out_all = out
open(outd + '/t_W.txt', 'w').write(', '.join(map(str, out_all)))
print('witness list chars', len(', '.join(map(str, out_all))))
