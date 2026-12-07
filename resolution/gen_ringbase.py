"""Lean proof that Cls (Ring k m) 0 t has NO width-w refutation (w <= 5), through a base Ring 7 18 with starts 0
and T0 (default 9): the merged L-lib-29609 file (main of open-goat/pequalnp-proofs, Apache-2.0) with its base
moved from starts 0, 1 to 0, T0. The base's model step uses a table of hole models (each satisfies every row
but one, found by SAT, checked by the kernel); its expansion step does not depend on the starts.
usage: gen_ringbase.py <unit id> k m t w out.lean [T0]"""
import sys, os, re
from pysat.solvers import Solver
uid, k, m, t, w, out = sys.argv[1], *map(int, sys.argv[2:6]), sys.argv[6]
T0 = int(sys.argv[7]) if len(sys.argv) > 7 else 9
def nbr(k, m, v):
    l = [(v // m) * m + (v % m + 1) % m]
    if (v % m) % 2 == 0 and v // m + 1 < k: l.append(v + m)
    if (v % m) % 2 == 1 and 1 <= v // m: l.append(v - m)
    return l
# ---- hole models of the base
tbl = [0] * 126
for d in range(126):
    cl = [[1], [-(T0 + 1)]]
    for v in range(126):
        if v != d:
            cl.append([-(v + 1)] + [y + 1 for y in nbr(7, 18, v)]); cl.append([v + 1] + [-(y + 1) for y in nbr(7, 18, v)])
    with Solver(name='cadical195', bootstrap_with=cl) as S:
        if S.solve():
            mdl = S.get_model(); tbl[d] = sum(1 << v for v in range(126) if mdl[v] > 0)
H = sum(1 for x in tbl if x)
assert H > 36, ('too few holes', H)
# ---- position map pi: cell -> base, sig v = min(v / m, 6) * 18 + pi[v % m], sig 0 = 0, sig t = T0
def chk(pi):
    sig = lambda v: min(v // m, 6) * 18 + pi[v % m]
    for v in range(k * m):
        N = nbr(k, m, v)
        if any(sig(y) == sig(v) for y in N): continue
        if sig(v) < 126 and all(any(sig(y) == z for y in N) for z in nbr(7, 18, sig(v))): continue
        return False
    return pi[0] == 0 and sig(t) == T0
def rec(p, pi):
    if p == m: return pi if chk(pi) else None
    for nxt in ([pi[-1] + 1, pi[-1]] if pi[-1] < 17 else [pi[-1]]):
        if p == t and nxt != T0: continue
        if p < t and nxt > T0: continue
        if 18 - nxt > m - p: continue
        r = rec(p + 1, pi + [nxt])
        if r: return r
    return None
pi = rec(1, [0])
if pi is None: sys.exit('no position map onto the base: this cell needs another base')
# ---- the file
REPO = os.environ.get('PNP_REPO', os.path.expanduser('~/pequalnp/pequalnp-proofs'))
src = open(os.path.join(REPO, 'lean/PEqualNP/Outside/L_lib_29609.lean')).read()
a = src.index('set_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\ntheorem sourceModel')
b = src.index('theorem consequence')
new_sm = f'''def holeTbl : List ℕ := {tbl}

def holeModel (d x : ℕ) : Bool := Nat.testBit (holeTbl.getD d 0) x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sourceModel (S : Rows) (hs : S.card ≤ 36) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 126 => holeTbl.getD i.val 0 ≠ 0)
  have hsize : holes.card = {H} := by decide +kernel
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  have check : ∀ d ∈ holes, units (holeModel d.val) ∧
      ∀ i : Fin 126, i ≠ d → rowOK (holeModel d.val) i := by
    unfold units rowOK
    have htail (i : Fin 126) : tail i =
        (((i.val / 18 * 18 + (i.val % 18 + 1) % 18) ::
        ((if i.val % 18 % 2 = 0 ∧ i.val / 18 + 1 < 7 then [i.val + 18] else []) ++
         (if i.val % 18 % 2 = 1 ∧ 1 ≤ i.val / 18 then [i.val - 18] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    decide +kernel
  exact ⟨holeModel d.val, (check d hd).1, fun i hi => (check d hd).2 i (fun he => hds (he ▸ hi))⟩
'''
src = src[:a] + new_sm + src[b:]
reps = [('def units (a : ℕ → Bool) := a 0 = true ∧ a 1 = false', f'def units (a : ℕ → Bool) := a 0 = true ∧ a {T0} = false'),
        ('{0,1}', f'{{0,{T0}}}'), ('{(1,false)}', f'{{({T0},false)}}'), ('⟨(1,false), by simp, h.1.2⟩', f'⟨({T0},false), by simp, h.1.2⟩'),
        ('(h1 : sig m pi t = 1)', f'(h1 : sig m pi t = {T0})'), ('{(1, false)}', f'{{({T0}, false)}}'),
        ('(sig m pi t, false) = (1, false)', f'(sig m pi t, false) = ({T0}, false)'),
        ('cls (ringL 7 18) 0 1', f'cls (ringL 7 18) 0 {T0}'),
        ('(fixed 1 (by simp [P])).trans ha.1.2', f'(fixed {T0} (by simp [P])).trans ha.1.2')]
for x, y in reps:
    assert x in src, x
    src = src.replace(x, y)
ns = uid.replace('-', '_')
src = src.replace('L_lib_29609', ns)
src = src.replace('¬ Der (Cls (Ring 13 28) 0 1) 5 ∅', f'¬ Der (Cls (Ring {k} {m}) 0 {t}) {w} ∅')
a = src.index('ring_no 13 28 1 5 ['); b = src.index(']', a)
src = src[:a] + f'ring_no {k} {m} {t} {w} {pi}' + src[b + 1:]
open(out, 'w').write(src)
print(uid, 'holes', H, 'pi', pi, 'bytes', len(src.encode()))
