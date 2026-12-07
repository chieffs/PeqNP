import itertools
E = [(0,1,2),(1,3,4),(2,4,5),(4,6,7),(6,8,9),(1,9,10),(11,3,10),(11,1,6),(3,2,7),(2,6,10),(1,8,7),(3,5,9),(11,2,9),(0,4,10)]
def realizable(v, pat):  # pat: dict row-index -> '1','0','*' for rows containing v
    others = [u for u in range(12) if u != v]
    for a in range(1 << 11):
        w = {u: (a >> i) & 1 for i, u in enumerate(others)}
        ok = True
        for r, e in enumerate(E):
            if v in e:
                rest = [w[u] for u in e if u != v]
                p = pat[r]
                if p == '*':
                    if rest[0] == rest[1]: ok = False; break
                else:
                    vals = rest + [int(p)]
                    if len(set(vals)) == 1: ok = False; break
            else:
                if len({w[u] for u in e}) == 1: ok = False; break
        if ok: return True
    return False
bad = []
for v in range(12):
    rows = [r for r, e in enumerate(E) if v in e]
    for pat in itertools.product('10*', repeat=len(rows)):
        if all(p == '1' for p in pat) or all(p == '0' for p in pat): continue
        P = dict(zip(rows, pat))
        if not realizable(v, P): bad.append((v, P))
print('unrealizable nontrivial patterns:', len(bad))
from collections import Counter
print(Counter(sum(1 for p in P.values() if p == '*') for v, P in bad))
for v, P in bad[:15]: print(v, P)
