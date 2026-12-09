import Mathlib
import PEqualNP.Defs.UniformTemplate

/-!
# IV-SIM-N1: the n = 1 base case of IV-SIM on `Defs/UniformTemplate` (og task 4e616c6a1f78)

IV-SIM is the Immerman-Vardi theorem (Immerman 1986, "Relational queries computable in
polynomial time", Inf. Control 68; Vardi 1982, "The complexity of relational query languages",
STOC) read on our template. The n = 1 base-case cut was proposed by TearGosling; the remark
that n = 1 must be treated apart (n ^ r = 1, so the clock gives only `T.length` rounds) is
leomarchetti's.

At n = 1 the mask space `m < 2 ^ (1 * 0 / 2) = 1` is `{0}`, so any decision `f` on masks is the
constant `f 0`. We prove more: two explicit lists answer a constant at **every** size n ≥ 1, at
every width r, ordered or not, using no variable at all:
* `constT true  = [PREV W1, NOT W1]`  (W1 stays the empty relation, W2 is all tuples),
* `constT false = [PREV W1]`          (W1 stays empty, never the full relation since n ^ r ≥ 1).
-/

namespace PEqualNP.UniformTemplate.IvSimN1

open PEqualNP.UniformTemplate

/-- the constant template: answers `b` on every graph of every size n ≥ 1 -/
def constT : Bool → List Rule
  | true => [.prev 1, .not 1]
  | false => [.prev 1]

theorem constT_wf (r : Nat) (o : Bool) (b : Bool) : WellFormed r o (constT b) = true := by
  cases b <;> simp [constT, WellFormed, wfAux]

/-- the true template: after one round the state is `[0, full]` and stays there -/
private theorem round_true (n r m y : Nat) :
    round n r m [.prev 1, .not 1] [0, y] = [0, 2 ^ (n ^ r) - 1] := by
  simp [round, evalRule, getRel]

private theorem iter_true (n r m : Nat) :
    ∀ k, iter n r m [.prev 1, .not 1] k [0, 2 ^ (n ^ r) - 1] = [0, 2 ^ (n ^ r) - 1]
  | 0 => rfl
  | k + 1 => by simp only [iter, round_true]; exact iter_true n r m k

private theorem round_false (n r m : Nat) : round n r m [.prev 1] [0] = [0] := by
  simp [round, evalRule, getRel]

private theorem iter_false (n r m : Nat) : ∀ k, iter n r m [.prev 1] k [0] = [0]
  | 0 => rfl
  | k + 1 => by simp only [iter, round_false]; exact iter_false n r m k

/-- the constant template answers `b` at every size n ≥ 1, width r and mask m -/
theorem answer_constT (b : Bool) {n : Nat} (hn : 1 ≤ n) (r m : Nat) :
    answer n r m (constT b) = b := by
  have hpos : 0 < n ^ r := Nat.pow_pos hn
  have hfull : 1 ≤ 2 ^ (n ^ r) - 1 := by
    have : 2 ≤ 2 ^ (n ^ r) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n ^ r) := Nat.pow_le_pow_right (by norm_num) hpos
    omega
  cases b
  · simp only [answer, constT, List.map, List.length]
    rw [iter_false]
    simp [getRel]
    omega
  · simp only [answer, constT, List.map, List.length]
    obtain ⟨k, hk⟩ : ∃ k, 2 * n ^ r = k + 1 := ⟨2 * n ^ r - 1, by omega⟩
    rw [show 0 + 1 + 1 = 2 by rfl, hk, iter, round_true, iter_true]
    simp [getRel]

/-- **IV-SIM-N1** (TearGosling's cut): every decision on the binary mask encoding is, at n = 1,
the answer of some ordered well-formed list, at any width r. -/
theorem ivsim_n1 (f : Nat → Bool) (r : Nat) :
    ∃ T : List Rule, WellFormed r true T = true ∧
      ∀ m, m < 2 ^ (1 * (1 - 1) / 2) → answer 1 r m T = f m := by
  refine ⟨constT (f 0), constT_wf r true _, fun m hm => ?_⟩
  have : m = 0 := by simpa using hm
  subst this
  exact answer_constT (f 0) le_rfl r 0

end PEqualNP.UniformTemplate.IvSimN1
