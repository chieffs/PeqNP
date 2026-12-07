import itertools
E = [(0,1,2),(1,3,4),(2,4,5),(4,6,7),(6,8,9),(1,9,10),(11,3,10),(11,1,6),(3,2,7),(2,6,10),(1,8,7),(3,5,9),(11,2,9),(0,4,10)]
deg = [sum(v in e for e in E) for v in range(12)]
print('degrees', deg)
def colorings_for(r, S):   # S[v] = set of other rows whose v-instance is with the copy-1 var of v
    vs = E[r]
    others = [u for u in range(12) if u not in vs]
    for al in itertools.product((0, 1), repeat=3):          # colour of copy-1 var of a,b,c; copy-2 var gets the opposite
        A = dict(zip(vs, al))
        # copy rows: copy1 = (al), copy2 = (1-al): both must be bichromatic
        if len(set(al)) == 1: continue
        for bits in range(1 << 9):
            w = {u: (bits >> i) & 1 for i, u in enumerate(others)}
            ok = True
            for s, e in enumerate(E):
                if s == r: continue
                cols = []
                for v in e:
                    if v in vs: cols.append(A[v] if s in S[v] else 1 - A[v])
                    else: cols.append(w[v])
                if len(set(cols)) == 1: ok = False; break
            if ok: return (al, bits)
    return None
total = fail = 0
for r, e in enumerate(E):
    if any(deg[v] < 3 for v in e): continue
    rows_of = {v: [s for s, f in enumerate(E) if v in f and s != r] for v in e}
    for choice in itertools.product(*[[set(c) for k in range(1, len(rows_of[v])) for c in itertools.combinations(rows_of[v], k)] for v in e]):
        S = dict(zip(e, choice))
        total += 1
        if colorings_for(r, S) is None:
            fail += 1
            if fail <= 5: print('uncolourable by the rule:', r, S)
print('tight k=15 configs', total, 'not coloured by the rule', fail)
