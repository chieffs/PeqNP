import PEqualNP.Library.Machines.Run

/-!
# Output length of a halting run (LIST-OUTPUT-COMPILE, og task bf42aa1f7796, cut piece B)

The length half of the list-output compile lemma: a run of a finite stack machine that ends in
`haltList tm ys` after `n` steps has `ys.length ≤ l.length + maxPush tm * n`, and
`ys.length ≤ maxPush tm * n` when the input and output stacks differ. A final micro-code loop
that rewrites the output stack symbol by symbol therefore costs `O(n + l.length)` steps, and
`O(n)` when `k₀ ≠ k₁`.

Reuses the library lemmas `run_length`, `initList_eq`, `haltList_eq` and `maxPush`
(`PEqualNP/Library/Machines/Run.lean`); this file only reads them off at the two end
configurations.
-/

namespace PEqualNP.Library.Universal

open Turing PEqualNP.Library.Machines

variable (tm : FinTM2)

/-- A halting run's output is at most the input length plus `maxPush` per step. -/
theorem output_length_le (l : List (tm.Γ tm.k₀)) (ys : List (tm.Γ tm.k₁)) (n : ℕ)
    (h : (flip bind (TM2.step tm.m))^[n] (some (initList tm l)) = some (haltList tm ys)) :
    ys.length ≤ l.length + maxPush tm * n := by
  have hb := run_length tm tm.k₁ n _ _ h
  rw [initList_eq, haltList_eq] at hb
  simp only [Function.update_self] at hb
  -- the initial stack `k₁` is `l` (when `k₁ = k₀`) or empty
  have hin : ∀ k, (Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l k).length ≤
      l.length := by
    intro k
    by_cases hk : k = tm.k₀
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  exact hb.trans (Nat.add_le_add_right (hin _) _)

/-- With distinct input and output stacks the output length is linear in the step count. -/
theorem output_length_le_of_ne (hk : tm.k₁ ≠ tm.k₀) (l : List (tm.Γ tm.k₀))
    (ys : List (tm.Γ tm.k₁)) (n : ℕ)
    (h : (flip bind (TM2.step tm.m))^[n] (some (initList tm l)) = some (haltList tm ys)) :
    ys.length ≤ maxPush tm * n := by
  have hb := run_length tm tm.k₁ n _ _ h
  rw [initList_eq, haltList_eq] at hb
  simpa [Function.update_of_ne hk] using hb

end PEqualNP.Library.Universal
