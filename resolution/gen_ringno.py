"""Lean proof that Cls (Ring k m) 0 t has no width-w refutation (w <= 5), by the merged parametric theorem
`ring_no` of L-lib-29609 (main of open-goat/pequalnp-proofs, Apache-2.0): it maps the cell onto the base
Ring 7 18, starts 0 and 1, through sig v = min(v / m, 6) * 18 + pi[v % m]. This script finds pi.
usage: gen_ringno.py <unit id> k m t w out.lean   (template: $PNP_REPO/lean/PEqualNP/Outside/L_lib_29609.lean)"""
import sys, os
uid, k, m, t, w, out = sys.argv[1], *map(int, sys.argv[2:6]), sys.argv[6]
def nbr(k, m, v):
    l = [(v // m) * m + (v % m + 1) % m]
    if (v % m) % 2 == 0 and v // m + 1 < k: l.append(v + m)
    if (v % m) % 2 == 1 and 1 <= v // m: l.append(v - m)
    return l
def chk(pi):
    sig = lambda v: min(v // m, 6) * 18 + pi[v % m]
    for v in range(k * m):
        N = nbr(k, m, v)
        if any(sig(y) == sig(v) for y in N): continue
        if sig(v) < 126 and all(any(sig(y) == z for y in N) for z in nbr(7, 18, sig(v))): continue
        return False
    return pi[0] == 0 and sig(t) == 1
def search():
    # pi: positions 0..m-1 of the cell onto 0..17 of the base ring, each step staying or advancing by one
    best = [None]
    def rec(p, pi):
        if p == m:
            return pi if chk(pi) else None
        for nxt in ([pi[-1] + 1, pi[-1]] if pi[-1] < 17 else [pi[-1]]):
            if p == t and nxt != 1: continue
            if 18 - nxt > m - p: continue        # must still reach 17 to wrap back to 0
            r = rec(p + 1, pi + [nxt])
            if r: return r
        return None
    return rec(1, [0])
pi = search()
if pi is None: sys.exit('no position map: this cell needs another base')
REPO = os.environ.get('PNP_REPO', os.path.expanduser('~/pequalnp/pequalnp-proofs'))
src = open(os.path.join(REPO, 'lean/PEqualNP/Outside/L_lib_29609.lean')).read()
ns = uid.replace('-', '_')
src = src.replace('L_lib_29609', ns)
src = src.replace('¬ Der (Cls (Ring 13 28) 0 1) 5 ∅', f'¬ Der (Cls (Ring {k} {m}) 0 {t}) {w} ∅')
a = src.index(f'ring_no 13 28 1 5 ['); b = src.index(']', a)
src = src[:a] + f'ring_no {k} {m} {t} {w} {pi}'.replace("'", '') + src[b + 1:]
open(out, 'w').write(src)
print(uid, 'pi', pi, 'bytes', len(src.encode()))
