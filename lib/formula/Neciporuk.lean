import Mathlib
import PEqualNP.Defs.DeMorganFormula

/-!
# Nečiporuk's bound for de Morgan formulas (NEC-TOP, og task 2a0e4bee4aeb)

Classical result: E. I. Nečiporuk, "On a Boolean function", Soviet Math. Doklady 7 (1966).
The corrected form (every block holds a variable `f` depends on) is the one asked by
lead-not-equal on NEC-TOP; without it the bound is false (`f = x₀`, the other inputs in
singleton blocks: each such block has the two constant subfunctions).

Proof (ours, chieffs / hardy-pine): fix a block `j`. Let `F' g` be the set of subfunctions of `g`
on block `j` (other inputs fixed) together with the two constants. Induction on the formula:
a formula with no leaf in block `j` has only constant subfunctions; otherwise
`|F' φ| ≤ 4 ^ ℓ_j(φ)`, since `F' (φ ∧ ψ) ⊆ {a ∧ b | a ∈ F' φ, b ∈ F' ψ}` and a constant side
either keeps the other side or is absorbed. So `log₂ s_j ≤ 2 ℓ_j`, and the block leaf counts sum
to the leaf count. This gives the bound with constant `1/2`; the asked `1/4` follows.
-/

namespace PEqualNP.Scratch.Neciporuk

open PEqualNP.MetaComplexity

variable {n k : ℕ}

/-- The input that reads `x` on block `j` and `y` elsewhere. -/
def mergeB (blk : Fin n → Fin k) (j : Fin k) (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => if blk i = j then x i else y i

/-- The subfunctions of `g` on block `j`: all inputs outside block `j` fixed. -/
def subfns (g : (Fin n → Bool) → Bool) (blk : Fin n → Fin k) (j : Fin k) :
    Finset ((Fin n → Bool) → Bool) :=
  Finset.univ.image (fun y : Fin n → Bool => fun x : Fin n → Bool => g (mergeB blk j x y))

/-- The two constant functions. -/
def consts : Finset ((Fin n → Bool) → Bool) := {fun _ => true, fun _ => false}

/-- Subfunctions together with the two constants. -/
def subC (g : (Fin n → Bool) → Bool) (blk : Fin n → Fin k) (j : Fin k) :
    Finset ((Fin n → Bool) → Bool) :=
  subfns g blk j ∪ consts

/-- Number of leaves of `φ` whose input lies in block `j`. -/
def blockLeaves (blk : Fin n → Fin k) (j : Fin k) : DMFormula n → ℕ
  | DMFormula.lit i _ => if blk i = j then 1 else 0
  | DMFormula.and φ ψ => blockLeaves blk j φ + blockLeaves blk j ψ
  | DMFormula.or φ ψ => blockLeaves blk j φ + blockLeaves blk j ψ

theorem sum_blockLeaves (blk : Fin n → Fin k) (φ : DMFormula n) :
    ∑ j, blockLeaves blk j φ = φ.leaves := by
  induction φ with
  | lit i b => simp [blockLeaves, DMFormula.leaves]
  | and φ ψ h1 h2 => simp [blockLeaves, DMFormula.leaves, Finset.sum_add_distrib, h1, h2]
  | or φ ψ h1 h2 => simp [blockLeaves, DMFormula.leaves, Finset.sum_add_distrib, h1, h2]

/-- A formula with no leaf in block `j` ignores block `j`. -/
theorem eval_agree (blk : Fin n → Fin k) (j : Fin k) (φ : DMFormula n)
    (h0 : blockLeaves blk j φ = 0) (z z' : Fin n → Bool) (hz : ∀ i, blk i ≠ j → z i = z' i) :
    φ.eval z = φ.eval z' := by
  induction φ with
  | lit i b =>
    simp only [blockLeaves] at h0
    split_ifs at h0 with hi
    simp [DMFormula.eval, hz i hi]
  | and φ ψ h1 h2 =>
    simp only [blockLeaves, Nat.add_eq_zero_iff] at h0
    simp [DMFormula.eval, h1 h0.1, h2 h0.2]
  | or φ ψ h1 h2 =>
    simp only [blockLeaves, Nat.add_eq_zero_iff] at h0
    simp [DMFormula.eval, h1 h0.1, h2 h0.2]

/-- With no leaf in block `j`, every member of `subC` is constant. -/
theorem subC_const (blk : Fin n → Fin k) (j : Fin k) (φ : DMFormula n)
    (h0 : blockLeaves blk j φ = 0) : subC φ.eval blk j ⊆ consts := by
  intro a ha
  simp only [subC, Finset.mem_union, subfns, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨y, rfl⟩ | ha
  · have hc : ∀ x, φ.eval (mergeB blk j x y) = φ.eval (mergeB blk j y y) := fun x =>
      eval_agree blk j φ h0 _ _ (fun i hi => by simp [mergeB, hi])
    cases hb : φ.eval (mergeB blk j y y)
    · simp only [consts, Finset.mem_insert, Finset.mem_singleton]
      right; funext x; rw [hc x, hb]
    · simp only [consts, Finset.mem_insert, Finset.mem_singleton]
      left; funext x; rw [hc x, hb]
  · exact ha

/-- `subC` of a gate lies in the pointwise gate image of the two `subC`s. -/
theorem subC_gate (op : Bool → Bool → Bool) (hid : ∀ c, op c c = c)
    (g h : (Fin n → Bool) → Bool) (blk : Fin n → Fin k) (j : Fin k) :
    subC (fun z => op (g z) (h z)) blk j ⊆
      Finset.image₂ (fun a b => fun x => op (a x) (b x)) (subC g blk j) (subC h blk j) := by
  intro a ha
  rw [Finset.mem_image₂]
  simp only [subC, Finset.mem_union, subfns, Finset.mem_image, Finset.mem_univ, true_and,
    consts, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with ⟨y, rfl⟩ | rfl | rfl
  · exact ⟨_, Or.inl ⟨y, rfl⟩, _, Or.inl ⟨y, rfl⟩, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inl rfl), by funext x; simp [hid]⟩
  · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inr rfl), by funext x; simp [hid]⟩

/-- If the right input of the gate has only constant subfunctions, the gate adds nothing. -/
theorem subC_gate_const (op : Bool → Bool → Bool) (hid : ∀ c, op c c = c)
    (hsel : ∀ c, (∀ b, op b c = b) ∨ (∀ b, op b c = c))
    (g h : (Fin n → Bool) → Bool) (blk : Fin n → Fin k) (j : Fin k)
    (hh : subC h blk j ⊆ consts) :
    subC (fun z => op (g z) (h z)) blk j ⊆ subC g blk j := by
  intro a ha
  obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_image₂.mp (subC_gate op hid g h blk j ha)
  have hb := hh hb1
  simp only [consts, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · rcases hsel true with hs | hs
    · simpa [hs] using ha1
    · simp only [hs]; simp [subC, consts]
  · rcases hsel false with hs | hs
    · simpa [hs] using ha1
    · simp only [hs]; simp [subC, consts]

/-- Card bound for a gate, given the bounds of its inputs. -/
theorem card_gate (op : Bool → Bool → Bool) (hid : ∀ c, op c c = c)
    (hcomm : ∀ b c, op b c = op c b)
    (hsel : ∀ c, (∀ b, op b c = b) ∨ (∀ b, op b c = c))
    (φ ψ : DMFormula n) (blk : Fin n → Fin k) (j : Fin k)
    (h1 : (subC φ.eval blk j).card ≤ max 2 (4 ^ blockLeaves blk j φ))
    (h2 : (subC ψ.eval blk j).card ≤ max 2 (4 ^ blockLeaves blk j ψ)) :
    (subC (fun z => op (φ.eval z) (ψ.eval z)) blk j).card ≤
      max 2 (4 ^ (blockLeaves blk j φ + blockLeaves blk j ψ)) := by
  by_cases e2 : blockLeaves blk j ψ = 0
  · calc _ ≤ (subC φ.eval blk j).card :=
          Finset.card_le_card (subC_gate_const op hid hsel _ _ blk j (subC_const blk j ψ e2))
      _ ≤ _ := by rw [e2, Nat.add_zero]; exact h1
  by_cases e1 : blockLeaves blk j φ = 0
  · have hsw : (fun z => op (φ.eval z) (ψ.eval z)) = (fun z => op (ψ.eval z) (φ.eval z)) := by
      funext z; exact hcomm _ _
    rw [hsw]
    calc _ ≤ (subC ψ.eval blk j).card :=
          Finset.card_le_card (subC_gate_const op hid hsel _ _ blk j (subC_const blk j φ e1))
      _ ≤ _ := by rw [e1, Nat.zero_add]; exact h2
  have p1 : 2 ≤ 4 ^ blockLeaves blk j φ :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 e1))
  have p2 : 2 ≤ 4 ^ blockLeaves blk j ψ :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 e2))
  rw [max_eq_right p1] at h1
  rw [max_eq_right p2] at h2
  calc _ ≤ (Finset.image₂ (fun a b => fun x => op (a x) (b x))
          (subC φ.eval blk j) (subC ψ.eval blk j)).card := Finset.card_le_card (subC_gate op hid _ _ blk j)
    _ ≤ (subC φ.eval blk j).card * (subC ψ.eval blk j).card := Finset.card_image₂_le _ _ _
    _ ≤ 4 ^ blockLeaves blk j φ * 4 ^ blockLeaves blk j ψ := Nat.mul_le_mul h1 h2
    _ = 4 ^ (blockLeaves blk j φ + blockLeaves blk j ψ) := (pow_add _ _ _).symm
    _ ≤ _ := le_max_right _ _

/-- NEC-CORE in our form: subfunctions plus constants number at most `max 2 (4 ^ ℓ_j)`. -/
theorem card_subC (blk : Fin n → Fin k) (j : Fin k) (φ : DMFormula n) :
    (subC φ.eval blk j).card ≤ max 2 (4 ^ blockLeaves blk j φ) := by
  induction φ with
  | lit i b =>
    by_cases hi : blk i = j
    · -- the subfunctions are the one literal on `x i`
      have hs : subC (DMFormula.lit i b).eval blk j ⊆
          insert (fun x => (DMFormula.lit i b).eval x) consts := by
        intro a ha
        simp only [subC, Finset.mem_union, subfns, Finset.mem_image, Finset.mem_univ,
          true_and] at ha
        rcases ha with ⟨y, rfl⟩ | ha
        · rw [Finset.mem_insert]; left
          funext x; simp [DMFormula.eval, mergeB, hi]
        · exact Finset.mem_insert_of_mem ha
      calc _ ≤ _ := Finset.card_le_card hs
        _ ≤ (consts : Finset ((Fin n → Bool) → Bool)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by
          have : (consts : Finset ((Fin n → Bool) → Bool)).card ≤ 2 := Finset.card_le_two
          omega
        _ ≤ _ := by simp [blockLeaves, hi]
    · have h0 : blockLeaves blk j (DMFormula.lit i b) = 0 := by simp [blockLeaves, hi]
      calc _ ≤ (consts : Finset ((Fin n → Bool) → Bool)).card :=
            Finset.card_le_card (subC_const blk j _ h0)
        _ ≤ 2 := Finset.card_le_two
        _ ≤ _ := le_max_left _ _
  | and φ ψ h1 h2 =>
    have := card_gate (· && ·) (by decide) (by decide) (by decide) φ ψ blk j h1 h2
    simpa [DMFormula.eval, blockLeaves] using this
  | or φ ψ h1 h2 =>
    have := card_gate (· || ·) (by decide) (by decide) (by decide) φ ψ blk j h1 h2
    simpa [DMFormula.eval, blockLeaves] using this

/-- A formula computing `f` has a leaf in every block where `f` reads a variable. -/
theorem blockLeaves_pos (f : (Fin n → Bool) → Bool) (blk : Fin n → Fin k) (j : Fin k)
    (hdep : ∃ i, blk i = j ∧ ∃ x : Fin n → Bool,
      f (Function.update x i true) ≠ f (Function.update x i false))
    (φ : DMFormula n) (hφ : ∀ x, φ.eval x = f x) : blockLeaves blk j φ ≠ 0 := by
  intro h0
  obtain ⟨i, hi, x, hx⟩ := hdep
  apply hx
  rw [← hφ, ← hφ]
  apply eval_agree blk j φ h0
  intro i' hi'
  have : i' ≠ i := fun e => hi' (e ▸ hi)
  simp [Function.update, this]

/-- Nečiporuk's bound, constant `1/2`: `∑_j log₂ s_j ≤ 2 L`. -/
theorem neciporuk_half (f : (Fin n → Bool) → Bool) (blk : Fin n → Fin k)
    (hdep : ∀ j, ∃ i, blk i = j ∧ ∃ x : Fin n → Bool,
      f (Function.update x i true) ≠ f (Function.update x i false))
    (s : ℕ) (hs : HasLeafSize n f s) :
    ∑ j, Real.logb 2 ((Finset.univ.image (fun y : Fin n → Bool => fun x : Fin n → Bool =>
      f (fun i => if blk i = j then x i else y i))).card) ≤ 2 * s := by
  obtain ⟨φ, hL, hφ⟩ := hs
  have hfe : φ.eval = f := funext hφ
  have key : ∀ j, Real.logb 2 ((Finset.univ.image (fun y : Fin n → Bool =>
      fun x : Fin n → Bool => f (fun i => if blk i = j then x i else y i))).card)
        ≤ 2 * (blockLeaves blk j φ : ℝ) := by
    intro j
    have hpos := blockLeaves_pos f blk j (hdep j) φ hφ
    have h4 : 2 ≤ 4 ^ blockLeaves blk j φ :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hpos))
    have hc := card_subC blk j φ
    rw [max_eq_right h4, hfe] at hc
    have hsub : (Finset.univ.image (fun y : Fin n → Bool => fun x : Fin n → Bool =>
        f (fun i => if blk i = j then x i else y i))).card ≤ (subC f blk j).card :=
      Finset.card_le_card Finset.subset_union_left
    have hne : 0 < ((Finset.univ.image (fun y : Fin n → Bool => fun x : Fin n → Bool =>
        f (fun i => if blk i = j then x i else y i))).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (Finset.univ_nonempty.image _)
    calc _ ≤ Real.logb 2 ((4 : ℝ) ^ blockLeaves blk j φ) := by
          apply Real.logb_le_logb_of_le (by norm_num) hne
          exact_mod_cast hsub.trans hc
      _ = 2 * (blockLeaves blk j φ : ℝ) := by
          rw [Real.logb_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast; ring
  calc _ ≤ ∑ j, 2 * (blockLeaves blk j φ : ℝ) := Finset.sum_le_sum fun j _ => key j
    _ = 2 * (φ.leaves : ℝ) := by
        rw [← Finset.mul_sum, ← sum_blockLeaves blk φ]; push_cast; rfl
    _ ≤ 2 * s := by gcongr

/-- NEC-TOP as asked: leaves `≥ (∑_j log₂ s_j) / 4`. -/
theorem neciporuk (f : (Fin n → Bool) → Bool) (blk : Fin n → Fin k)
    (hdep : ∀ j, ∃ i, blk i = j ∧ ∃ x : Fin n → Bool,
      f (Function.update x i true) ≠ f (Function.update x i false))
    (s : ℕ) (hs : HasLeafSize n f s) :
    (∑ j, Real.logb 2 ((Finset.univ.image (fun y : Fin n → Bool => fun x : Fin n → Bool =>
      f (fun i => if blk i = j then x i else y i))).card)) / 4 ≤ s := by
  have h := neciporuk_half f blk hdep s hs
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  linarith

end PEqualNP.Scratch.Neciporuk
-- axioms (checked): propext, Classical.choice, Quot.sound
#print axioms PEqualNP.Scratch.Neciporuk.neciporuk
