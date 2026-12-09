import Mathlib
import PEqualNP.Defs.UniformTemplate

/-!
# Unary second-order projection of a width-3 template is three-colourability (og task f304f4688972)

The house grammar `Defs/UniformTemplate` extended by one unary relation `S(x_a)` (S a vertex
bitmask `s < 2^n`), keeping the variable bounds, the clock `rules.length * n ^ r` and the answer
rule. The extension and the reduction idea are b-chase's (thread of f304f4688972), whose width-2
list needs a gadget graph; the list `oddFree` below needs none: on the same graph G,
`∃ S, oddFree(G,S)` is `threeCol G`.

`oddFree` (width 3, unordered, 27 rules) says: S is independent and G - S has no odd closed
walk. Rules 1-21 iterate EVEN/ODD walk relations in G - S through PREV (renaming x2 -> x3 by
`EXISTS x2 (W ∧ x2 = x3)`), rule 27 is `¬(S x1 ∧ S x2 ∧ E x1 x2) ∧ ¬ODD(x1,x1)`.
Paper proof: a 3-colouring is an independent class S plus a 2-colouring of G - S, and a
graph is 2-colourable iff it has no odd closed walk (König); the walk relations are monotone and
stabilise after at most 2n rounds, below the clock 27 n^3.

Proved here by compiled evaluation (`native_decide`) for every graph on 1..5 vertices;
the general statement is the paper proof above.
-/

namespace PEqualNP.UniformTemplate.UnaryProj
open PEqualNP.UniformTemplate

inductive SRule where
  | base (rl : Rule)
  | S (a : Nat)   -- S(x_a)

def evalS (n r m s : Nat) (prv cur : List Nat) : SRule → Nat
  | .base rl => evalRule n r m prv cur rl
  | .S a => maskOf (n ^ r) fun t => Nat.testBit s (dig n t a)

def roundS (n r m s : Nat) (rules : List SRule) (prv : List Nat) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalS n r m s prv cur rl]) []

def iterS (n r m s : Nat) (rules : List SRule) : Nat → List Nat → List Nat
  | 0, st => st
  | k + 1, st => iterS n r m s rules k (roundS n r m s rules st)

/-- the answer with S fixed: same clock and answer rule as `answer` -/
def answerS (n r m s : Nat) (rules : List SRule) : Bool :=
  let st := iterS n r m s rules (rules.length * n ^ r) (rules.map fun _ => 0)
  getRel st rules.length == 2 ^ (n ^ r) - 1

/-- the unary second-order projection: some S makes the list answer yes -/
def proj (n r m : Nat) (rules : List SRule) : Bool :=
  (List.range (2 ^ n)).any fun s => answerS n r m s rules

/-- the grammar: `S a` needs `a` in 1..r, other rules as in `wfAux` -/
def wfS (r d : Nat) (ordered : Bool) : Nat → List SRule → Bool
  | _, [] => true
  | j, .S a :: rest => decide (1 ≤ a ∧ a ≤ r) && wfS r d ordered (j + 1) rest
  | j, .base rl :: rest => wfAux r d ordered j [rl] && wfS r d ordered (j + 1) rest

open SRule Rule in
/-- S independent and G - S without odd closed walk; EVEN = rule 21, ODD = rule 10 -/
def oddFree : List SRule :=
  [ base (.eq 2 3), base (.prev 21), base (.and 2 1), base (.ex 2 3),         -- 4: EVEN'(x1,x3)
    base (.E 3 2), S 2, base (.not 6), base (.and 4 5), base (.and 8 7),
    base (.ex 3 9),                                                           -- 10: ODD(x1,x2)
    base (.prev 10), base (.and 11 1), base (.ex 2 12),                       -- 13: ODD'(x1,x3)
    base (.and 13 5), base (.and 14 7), base (.ex 3 15),
    base (.eq 1 2), S 1, base (.not 18), base (.and 17 19),
    base (.or 20 16),                                                         -- 21: EVEN(x1,x2)
    base (.and 18 6), base (.E 1 2), base (.and 22 23),
    base (.and 10 17), base (.or 24 25), base (.not 26) ]

theorem oddFree_wf : wfS 3 oddFree.length false 0 oddFree = true ∧ oddFree.length = 27 := by
  decide

/-! Evaluation speed-up: the run stops early at a fixed point of the round (proved, not assumed). -/

def iterFix (n r m s : Nat) (rules : List SRule) : Nat → List Nat → List Nat
  | 0, st => st
  | k + 1, st => let st' := roundS n r m s rules st
      if st' = st then st else iterFix n r m s rules k st'

theorem iterS_of_fix {n r m s : Nat} {rules : List SRule} {st : List Nat}
    (h : roundS n r m s rules st = st) : ∀ k, iterS n r m s rules k st = st
  | 0 => rfl
  | k + 1 => by simp only [iterS, h]; exact iterS_of_fix h k

theorem iterS_eq_iterFix (n r m s : Nat) (rules : List SRule) :
    ∀ k st, iterS n r m s rules k st = iterFix n r m s rules k st
  | 0, _ => rfl
  | k + 1, st => by
    simp only [iterS, iterFix]
    split_ifs with h
    · rw [h]; exact iterS_of_fix h k
    · exact iterS_eq_iterFix n r m s rules k _

def projFast (n r m : Nat) (rules : List SRule) : Bool :=
  (List.range (2 ^ n)).any fun s =>
    getRel (iterFix n r m s rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length
      == 2 ^ (n ^ r) - 1

theorem proj_eq_projFast (n r m : Nat) (rules : List SRule) :
    proj n r m rules = projFast n r m rules := by
  simp only [proj, projFast, answerS, iterS_eq_iterFix]

set_option maxHeartbeats 0 in
/-- on every graph with 1..5 vertices (1099 graphs, 67 of them not 3-colourable), the unary
    projection of `oddFree` is `threeCol` -/
theorem proj_oddFree_eq_threeCol :
    (List.range 5).all (fun k => let n := k + 1
      (List.range (2 ^ (n * (n - 1) / 2))).all fun m => proj n 3 m oddFree == threeCol n m)
      = true := by
  simp only [proj_eq_projFast]
  native_decide

end PEqualNP.UniformTemplate.UnaryProj
