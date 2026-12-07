#!/usr/bin/env python3
"""Self-contained Lean proof that a CNF is unsatisfiable, from a CaDiCaL LRAT proof, for unit files that
may import only PEqualNP.Defs: the kernel LRAT checker of PEqualNP.Library.LRAT.Checker (main) is embedded,
comments stripped, under the file's own namespace.

usage: cnf2lean.py f.cnf p.lrat out.lean NAMESPACE [--seg HINTS]
The checker is read from $PNP_REPO/lean/PEqualNP/Library/LRAT/Checker.lean (PNP_REPO: your clone of
open-goat/pequalnp-proofs, Apache-2.0; default ~/pequalnp/pequalnp-proofs).
  NAMESPACE   e.g. PEqualNP.Outside.L_lib_12345 (the checker goes in NAMESPACE.LRAT)
  --seg H     cut the certificate into segments of about H hints (one theorem each)
Writes definitions `cnf : List (List Nat)` and the theorem `cnf_unsat : ¬ LRAT.FormulaSat cnf`
inside `namespace NAMESPACE` (the file is left open for a binding lemma and the unit's theorem).
Literal encoding: DIMACS v -> 2v, -v -> 2v+1 (variables start at 1, so no literal is 0)."""
import sys, re, os
from collections import Counter

args = sys.argv[1:]
def opt(name, dflt):
    if name in args:
        i = args.index(name); v = args[i + 1]; del args[i:i + 2]; return int(v)
    return dflt
seg = opt('--seg', 0)
cnf_path, lrat_path, out_path, NS = args[:4]
HERE = os.path.dirname(os.path.abspath(__file__))

def lit(x): return 2 * x if x > 0 else 2 * (-x) + 1

# ---- formula
F = []
for line in open(cnf_path):
    line = line.strip()
    if not line or line[0] in 'cp%': continue
    xs = list(map(int, line.split()))
    assert xs[-1] == 0
    F.append([lit(x) for x in xs[:-1]])
nF = len(F)

# ---- proof (text LRAT; ids of formula clauses are 1..nF)
steps = {}          # id -> (lits, hints)
order = []
for line in open(lrat_path):
    xs = line.split()
    if not xs or xs[1] == 'd': continue
    i = int(xs[0]); xs = list(map(int, xs[1:]))
    z = xs.index(0)
    lits = [lit(x) for x in xs[:z]]; hints = xs[z + 1:-1]
    if any(h < 0 for h in hints): sys.exit('RAT step (negative hint) not supported: RUP only')
    steps[i] = (lits, hints); order.append(i)
goal = next(i for i in order if not steps[i][0])
# trim: only steps the empty clause depends on
need, st = set(), [goal]
while st:
    i = st.pop()
    if i in need or i <= nF: continue
    need.add(i); st += [h for h in steps[i][1] if h > nF]
order = [i for i in order if i in need and i <= goal]

# ---- keys: most used clauses get the smallest keys (near the trie root)
use = Counter(h for i in order for h in steps[i][1])
ids = sorted(set(list(use) + order), key=lambda i: -use[i])
key = {i: k for k, i in enumerate(ids)}
fk = [key[i + 1] + 1 if (i + 1) in key else 0 for i in range(nF)]     # formula clause i has id i+1

# ---- tokens: key, literals, 0, then hints with claimed unit literals
clauses = {i + 1: set(F[i]) for i in range(nF)}
toks = []
nh = 0
for i in order:
    lits, hints = steps[i]
    falsev = set(lits)             # literals known false (start: the clause itself)
    toks.append(key[i]); toks += lits; toks.append(0)
    done = False
    for h in hints:
        D = clauses[h]; rest = D - falsev
        toks.append(key[h]); nh += 1
        if not rest: done = True; break
        assert len(rest) == 1, ('hint not unit', i, h)
        u = rest.pop(); toks.append(u); falsev.add(u ^ 1)
    assert done, ('no conflict', i)
    clauses[i] = set(lits)

# ---- packing: W-bit fields, up to 1024 per word, sentinel top bit
W = max(max(toks), 1).bit_length()
def pack(ts):
    words = []
    for j in range(0, len(ts), 1024):
        w = 1
        for t in reversed(ts[j:j + 1024]): w = (w << W) | t
        words.append(w)
    return words

# ---- checker source: main's Checker.lean, comments stripped, namespace renamed
REPO = os.environ.get('PNP_REPO', os.path.expanduser('~/pequalnp/pequalnp-proofs'))
src = open(os.path.join(REPO, 'lean/PEqualNP/Library/LRAT/Checker.lean')).read()
src = re.sub(r'/-.*?-/', '', src, flags=re.S)
src = '\n'.join(l for l in (re.sub(r'--.*$', '', l).rstrip() for l in src.split('\n')))
src = re.sub(r'\n{3,}', '\n\n', src).strip() + '\n'
assert '"' not in src
body = src.split('namespace PEqualNP.Library.LRAT', 1)[1].rsplit('end PEqualNP.Library.LRAT', 1)[0]

def lst(xs): return '[' + ', '.join(map(str, xs)) + ']'
out = ['import Mathlib', 'import PEqualNP.Defs', '', f'namespace {NS}', '', 'namespace LRAT', body.strip('\n'), '',
       'end LRAT', '', 'open LRAT', '',
       'def cnf : List (List Nat) := [' + ',\n  '.join(lst(c) for c in F) + ']', '',
       f'def cnfKeys : List Nat := {lst(fk)}', '']
words = pack(toks)
if not seg:
    out += [f'def cert : List Nat := {lst(words)}', '',
            'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
            f'theorem cert_ok : checkW cnf cnfKeys {W} cert = true := by decide +kernel', '',
            'theorem cnf_unsat : ¬ FormulaSat cnf := checkW_sound cnf cnfKeys ' + f'{W} cert cert_ok', '']
else:
    # cut the steps into segments of about `seg` hints; at each cut, the live clauses (defined before,
    # used after) are stated as entries key+1 :: lits
    groups, cur, cnt = [], [], 0
    per = {}   # tokens of each step, and its hint count
    for i in order:
        lits, hints = steps[i]; falsev = set(lits); t = [key[i]] + lits + [0]
        for h in hints:
            D = clauses[h]; rest = D - falsev; t.append(key[h])
            if not rest: break
            u = next(iter(rest)); t.append(u); falsev.add(u ^ 1)
        per[i] = (t, sum(1 for x in hints))
    for i in order:
        cur.append(i); cnt += per[i][1]
        if cnt >= seg: groups.append(cur); cur, cnt = [], 0
    if cur: groups.append(cur)
    defined_at = {}
    for g, grp in enumerate(groups):
        for i in grp: defined_at[i] = g
    def live(g):   # clauses defined before group g (formula: -1) and used in groups >= g
        used = set()
        for grp in groups[g:]:
            for i in grp: used.update(h for h in steps[i][1])
        return sorted((h for h in used if defined_at.get(h, -1) < g), key=lambda h: key[h])
    def entries(hs): return '[' + ', '.join(lst([key[h] + 1] + sorted(clauses[h])) for h in hs) + ']'
    G = len(groups)
    for g, grp in enumerate(groups):
        ts = [x for i in grp for x in per[i][0]]
        out.append(f'def cert{g} : List Nat := {lst(pack(ts))}')
        if g < G - 1: out.append(f'def live{g + 1} : List (List Nat) := {entries(live(g + 1))}')
        out.append('')
    thm = []
    for g in range(G):
        call = (f'checkFirst cnf cnfKeys {W} cert0 live1' if g == 0 else
                f'checkLast live{g} {W} cert{g}' if g == G - 1 else f'checkSeg live{g} {W} cert{g} live{g + 1}')
        out += ['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                f'theorem seg{g}_ok : {call} = true := by decide +kernel', '']
    out.append('theorem cnf_unsat : ¬ FormulaSat cnf := by')
    out.append('  rintro ⟨a, ha⟩')
    out.append('  have h1 := checkFirst_sound cnf cnfKeys ' + f'{W} cert0 live1 seg0_ok a ha')
    for g in range(1, G - 1):
        out.append(f'  have h{g + 1} := checkSeg_sound live{g} {W} cert{g} live{g + 1} seg{g}_ok a h{g}')
    out.append(f'  exact checkLast_sound live{G - 1} {W} cert{G - 1} seg{G - 1}_ok a h{G - 1}')
    out.append('')
    assert G >= 2, 'use no --seg for a single segment'
open(out_path, 'w').write('\n'.join(out))
print(f'clauses {nF} steps {len(order)} hints {nh} tokens {len(toks)} W {W} bytes {os.path.getsize(out_path)}')
