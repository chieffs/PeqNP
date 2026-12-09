import Mathlib

/-!
# Alman–Chen assembly frame (AC-ASSEMBLY, task 4bf0d46a2c74)

The diagonal step of Alman–Chen, "Efficient Construction of Rigid Matrices Using an NP Oracle"
(FOCS 2019), in abstract form; the BHPT paper (Bhangale–Harsha–Paradise–Tal, "Rigid Matrices
From Rectangular PCPs", arXiv 2005.03123) restates it.

* `L n := ∃ π, acc n π`: a unary language (one input `1^n` per length) with proofs `π : P n`.
* `F`: the class of "fast" languages (for example `NTIME[2^n / n^ω(1)]`), closed under finite
  patches.
* `hfast`: (the missing analytic step) the language "some accepting proof is NOT rigid" is fast.
* `hhard`: the Williams/Žák diagonal frame: `L ∉ F` (nondeterministic time hierarchy).

Conclusion: for infinitely many `n`, `1^n ∈ L` and every accepting proof is rigid. So the least
accepting proof, which a P^NP machine finds bit by bit with NP queries, is rigid.
-/

namespace PeqNP.Rigidity.AlmanChenFrame

open Filter

open Classical in
/-- `(r, s)`-rigidity over a field: changing at most `s` entries leaves rank above `r`. -/
def Rigid {F : Type*} [Field F] {d : ℕ} (r s : ℕ) (M : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ S : Matrix (Fin d) (Fin d) F,
    (Finset.univ.filter (fun ij : Fin d × Fin d => S ij.1 ij.2 ≠ 0)).card ≤ s →
      r < (M - S).rank

/-- The diagonal step: if non-rigid acceptance is fast and `L` is not, then infinitely often
`L` holds and every accepting proof is rigid. -/
theorem frequently_all_rigid {P : ℕ → Type*} (acc R : ∀ n, P n → Prop)
    (F : Set (ℕ → Prop))
    (hpatch : ∀ L ∈ F, ∀ (N : ℕ) (L0 : ℕ → Prop), (fun n => if n < N then L0 n else L n) ∈ F)
    (hfast : (fun n => ∃ π, acc n π ∧ ¬ R n π) ∈ F)
    (hhard : (fun n => ∃ π, acc n π) ∉ F) :
    ∃ᶠ n in atTop, (∃ π, acc n π) ∧ ∀ π, acc n π → R n π := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 h)
  refine hhard ?_
  convert hpatch _ hfast N (fun n => ∃ π, acc n π) using 1
  funext n
  by_cases hn : n < N
  · simp [hn]
  · simp only [hn, ite_false]
    refine propext ⟨fun ⟨π, hπ⟩ => ?_, fun ⟨π, hπ, _⟩ => ⟨π, hπ⟩⟩
    by_contra hno
    exact hN n (not_lt.1 hn) ⟨⟨π, hπ⟩, fun π' hπ' => by
      by_contra hr; exact hno ⟨π', hπ', hr⟩⟩

/-- The P^NP output: with a finite linear order on proofs (lexicographic order on bit strings),
the least accepting proof is rigid infinitely often. -/
theorem frequently_least_rigid {P : ℕ → Type*} [∀ n, LinearOrder (P n)] [∀ n, Finite (P n)]
    (acc R : ∀ n, P n → Prop) (F : Set (ℕ → Prop))
    (hpatch : ∀ L ∈ F, ∀ (N : ℕ) (L0 : ℕ → Prop), (fun n => if n < N then L0 n else L n) ∈ F)
    (hfast : (fun n => ∃ π, acc n π ∧ ¬ R n π) ∈ F)
    (hhard : (fun n => ∃ π, acc n π) ∉ F) :
    ∃ᶠ n in atTop, ∃ π, acc n π ∧ (∀ π', acc n π' → π ≤ π') ∧ R n π := by
  refine (frequently_all_rigid acc R F hpatch hfast hhard).mono fun n ⟨⟨π, hπ⟩, hall⟩ => ?_
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min {x | acc n x} ⟨π, hπ⟩
  exact ⟨m, hm, fun x hx => not_lt.1 (hmin x hx), hall m hm⟩

/-- Matrix instance: proofs are `d n × d n` matrices over `F`, rigidity is `Rigid (r n) (s n)`. -/
theorem frequently_all_rigid_matrix {K : Type*} [Field K] (d r s : ℕ → ℕ)
    (acc : ∀ n, Matrix (Fin (d n)) (Fin (d n)) K → Prop) (F : Set (ℕ → Prop))
    (hpatch : ∀ L ∈ F, ∀ (N : ℕ) (L0 : ℕ → Prop), (fun n => if n < N then L0 n else L n) ∈ F)
    (hfast : (fun n => ∃ M, acc n M ∧ ¬ Rigid (r n) (s n) M) ∈ F)
    (hhard : (fun n => ∃ M, acc n M) ∉ F) :
    ∃ᶠ n in atTop, (∃ M, acc n M) ∧ ∀ M, acc n M → Rigid (r n) (s n) M :=
  frequently_all_rigid acc (fun n M => Rigid (r n) (s n) M) F hpatch hfast hhard

end PeqNP.Rigidity.AlmanChenFrame
