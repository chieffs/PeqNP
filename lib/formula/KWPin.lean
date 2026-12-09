import Mathlib
import PEqualNP.Defs.DeMorganFormula

/-!
# KW-PIN: the formula-to-protocol half of Karchmer–Wigderson (og task e4a7e8bdb688)

Classical result: M. Karchmer and A. Wigderson, "Monotone circuits for connectivity require
super-logarithmic depth", STOC 1988 / SIAM J. Discrete Math. 3 (1990): a formula of depth `d`
for `f` gives a protocol of depth `d` for the relation `R_f`.
Stated here over the library `DMFormula`, with no new definitions: the protocol is abstracted to
any rectangle relation `Q A B d` closed under a leaf (a coordinate separating `A` from `B`),
depth growth, Alice split and Bob split. `D` is any depth measure (`lit ↦ 0`,
`and/or ↦ max + 1`). An outside proposal of the same shape was posted on the thread by
lizthegrey; this file is our own check of it.

Proof: induction on `p`, generalised to every subrectangle `A ⊆ p⁻¹(true)`, `B ⊆ p⁻¹(false)`.
For `and`, Bob splits `B` along the two false sets; for `or`, Alice splits `A` along the
two true sets.
-/

namespace PEqualNP.MetaComplexity

theorem kw_pin {n : ℕ} (D : DMFormula n → ℕ)
    (hlit : ∀ i b, D (DMFormula.lit i b) = 0)
    (hand : ∀ φ ψ, D (DMFormula.and φ ψ) = max (D φ) (D ψ) + 1)
    (hor : ∀ φ ψ, D (DMFormula.or φ ψ) = max (D φ) (D ψ) + 1)
    (Q : Set (Fin n → Bool) → Set (Fin n → Bool) → ℕ → Prop)
    (hleaf : ∀ (A B : Set (Fin n → Bool)) (i : Fin n),
      (∀ x ∈ A, ∀ y ∈ B, x i ≠ y i) → Q A B 0)
    (hmono : ∀ A B d d', Q A B d → d ≤ d' → Q A B d')
    (halice : ∀ A₁ A₂ B d, Q A₁ B d → Q A₂ B d → Q (A₁ ∪ A₂) B (d + 1))
    (hbob : ∀ A B₁ B₂ d, Q A B₁ d → Q A B₂ d → Q A (B₁ ∪ B₂) (d + 1))
    (p : DMFormula n) :
    Q {x | p.eval x = true} {y | p.eval y = false} (D p) := by
  suffices h : ∀ A B, A ⊆ {x | p.eval x = true} → B ⊆ {y | p.eval y = false} → Q A B (D p) from
    h _ _ subset_rfl subset_rfl
  induction p with
  | lit i b =>
    intro A B hA hB
    rw [hlit]
    refine hleaf A B i fun x hx y hy hxy => ?_
    have h1 := hA hx; have h2 := hB hy
    simp only [Set.mem_ofPred_eq, DMFormula.eval] at h1 h2
    cases b <;> simp_all
  | and φ ψ ihφ ihψ =>
    intro A B hA hB
    have hAφ : A ⊆ {x | φ.eval x = true} := fun x hx => by
      have := hA hx; simp_all [DMFormula.eval]
    have hAψ : A ⊆ {x | ψ.eval x = true} := fun x hx => by
      have := hA hx; simp_all [DMFormula.eval]
    have hsplit : B = (B ∩ {y | φ.eval y = false}) ∪ (B ∩ {y | ψ.eval y = false}) := by
      ext y; constructor
      · intro hy; have := hB hy
        simp only [Set.mem_ofPred_eq, DMFormula.eval, Bool.and_eq_false_iff] at this
        rcases this with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    rw [hand, hsplit]
    exact hbob _ _ _ _
      (hmono _ _ _ _ (ihφ _ _ hAφ Set.inter_subset_right) (le_max_left _ _))
      (hmono _ _ _ _ (ihψ _ _ hAψ Set.inter_subset_right) (le_max_right _ _))
  | or φ ψ ihφ ihψ =>
    intro A B hA hB
    have hBφ : B ⊆ {y | φ.eval y = false} := fun y hy => by
      have := hB hy; simp_all [DMFormula.eval]
    have hBψ : B ⊆ {y | ψ.eval y = false} := fun y hy => by
      have := hB hy; simp_all [DMFormula.eval]
    have hsplit : A = (A ∩ {x | φ.eval x = true}) ∪ (A ∩ {x | ψ.eval x = true}) := by
      ext x; constructor
      · intro hx; have := hA hx
        simp only [Set.mem_ofPred_eq, DMFormula.eval, Bool.or_eq_true] at this
        rcases this with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hor, hsplit]
    exact halice _ _ _ _
      (hmono _ _ _ _ (ihφ _ _ Set.inter_subset_right hBφ) (le_max_left _ _))
      (hmono _ _ _ _ (ihψ _ _ Set.inter_subset_right hBψ) (le_max_right _ _))

end PEqualNP.MetaComplexity
