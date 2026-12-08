import Mathlib
import PEqualNP.Defs.DeMorganFormula
import PEqualNP.Scratch.Neciporuk

/-!
# An explicit function where Nečiporuk's sum reaches `n² / log n` (NECIPORUK, og task a36d277a7307)

Inputs: `m` address blocks of `ℓ` bits and `2^ℓ` data cells indexed by `Fin ℓ → Bool`;
`f x = ⋁_j data[addr_j x]` (an addressed-OR, a standard Nečiporuk-type example; Nečiporuk 1966,
see also Wegener, *The Complexity of Boolean Functions*, §8.7 for the indirect-storage-access
family). The blocks are the `m` address blocks and one data block.

Count (ours, chieffs / hardy-pine): set the other addresses to the all-false cell `c0` and the data
to `d` with `d c0 = false`; the subfunction on block `j` is `x ↦ d (addr_j x)`, and these are
pairwise different, so block `j` has at least `2^(2^ℓ - 1)` subfunctions. With
`neciporuk_half` (lib/formula/Neciporuk.lean, chieffs/PeqNP a44bb63): `m (2^ℓ - 1) ≤ 2 L`.
For `ℓ = 2^r`, `m = 2^(ℓ - r)`: `n = 2^(ℓ+1)` and `n² ≤ 16 (log₂ n) L`.
-/

namespace PEqualNP.Scratch.Neciporuk

open PEqualNP.MetaComplexity

/-- `Fin ℓ → Bool` numbered as `Fin (2^ℓ)` (base two digits). -/
def cubeEquiv (ℓ : ℕ) : (Fin ℓ → Bool) ≃ Fin (2 ^ ℓ) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- Input numbering: address bit `(j, t)` and data cell `a`. -/
def enc (m ℓ : ℕ) : (Fin m × Fin ℓ) ⊕ (Fin ℓ → Bool) ≃ Fin (m * ℓ + 2 ^ ℓ) :=
  (Equiv.sumCongr finProdFinEquiv (cubeEquiv ℓ)).trans finSumFinEquiv

/-- The address held by block `j`. -/
def addr {m ℓ : ℕ} (x : Fin (m * ℓ + 2 ^ ℓ) → Bool) (j : Fin m) : Fin ℓ → Bool :=
  fun t => x (enc m ℓ (Sum.inl (j, t)))

/-- The addressed OR: some block addresses a data cell holding `true`. -/
def fNec (m ℓ : ℕ) (x : Fin (m * ℓ + 2 ^ ℓ) → Bool) : Bool :=
  decide (∃ j : Fin m, x (enc m ℓ (Sum.inr (addr x j))) = true)

/-- Blocks: address block `j` is `j.castSucc`; the data cells form block `last m`. -/
def blkNec (m ℓ : ℕ) (i : Fin (m * ℓ + 2 ^ ℓ)) : Fin (m + 1) :=
  match (enc m ℓ).symm i with
  | Sum.inl p => p.1.castSucc
  | Sum.inr _ => Fin.last m

/-- Build an input from its values on address bits and data cells. -/
def mk {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool) :
    Fin (m * ℓ + 2 ^ ℓ) → Bool :=
  fun i => match (enc m ℓ).symm i with
  | Sum.inl p => A p.1 p.2
  | Sum.inr a => D a

@[simp] theorem mk_inl {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool)
    (j : Fin m) (t : Fin ℓ) : mk A D (enc m ℓ (Sum.inl (j, t))) = A j t := by
  simp [mk]

@[simp] theorem mk_inr {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool)
    (a : Fin ℓ → Bool) : mk A D (enc m ℓ (Sum.inr a)) = D a := by
  simp [mk]

@[simp] theorem blk_inl (m ℓ : ℕ) (j : Fin m) (t : Fin ℓ) :
    blkNec m ℓ (enc m ℓ (Sum.inl (j, t))) = j.castSucc := by
  simp [blkNec]

@[simp] theorem blk_inr (m ℓ : ℕ) (a : Fin ℓ → Bool) :
    blkNec m ℓ (enc m ℓ (Sum.inr a)) = Fin.last m := by
  simp [blkNec]

@[simp] theorem addr_mk {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool)
    (j : Fin m) : addr (mk A D) j = A j := by
  funext t; simp [addr]

theorem fNec_mk {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool) :
    fNec m ℓ (mk A D) = decide (∃ j, D (A j) = true) := by
  simp only [fNec, addr_mk, mk_inr]

theorem mk_eta {m ℓ : ℕ} (x : Fin (m * ℓ + 2 ^ ℓ) → Bool) :
    x = mk (fun j t => x (enc m ℓ (Sum.inl (j, t)))) (fun a => x (enc m ℓ (Sum.inr a))) := by
  funext i
  obtain ⟨v, rfl⟩ := (enc m ℓ).surjective i
  rcases v with ⟨j, t⟩ | a <;> simp

/-- The cleared data: cell `c0` (the all-false address) set to `false`. -/
def clr {ℓ : ℕ} (d : (Fin ℓ → Bool) → Bool) : (Fin ℓ → Bool) → Bool :=
  fun a => if a = (fun _ => false) then false else d a

/-- The subfunction on address block `j` for the outside input with all other addresses at `c0`
and data `clr d`. -/
theorem sub_eq {m ℓ : ℕ} (j : Fin m) (d : (Fin ℓ → Bool) → Bool)
    (x : Fin (m * ℓ + 2 ^ ℓ) → Bool) :
    fNec m ℓ (mergeB (blkNec m ℓ) j.castSucc x (mk (fun _ _ => false) (clr d))) =
      clr d (fun t => x (enc m ℓ (Sum.inl (j, t)))) := by
  rw [mk_eta (mergeB _ _ _ _), fNec_mk]
  simp only [mergeB, blk_inl, blk_inr, Fin.castSucc_inj, mk_inl, mk_inr,
    (Fin.castSucc_lt_last j).ne', ite_false]
  cases h : clr d (fun t => x (enc m ℓ (Sum.inl (j, t))))
  · simp only [decide_eq_false_iff_not, not_exists]
    intro j'
    by_cases hj : j' = j
    · subst hj; simpa using h
    · have : (fun t => if j' = j then x (enc m ℓ (Sum.inl (j', t))) else false) =
          fun _ => false := by funext t; simp [hj]
      simp only [hj, ite_false]
      simp [clr]
  · simp only [decide_eq_true_eq]
    exact ⟨j, by simpa using h⟩

/-- Address block `j` has at least `2^(2^ℓ) / 2` subfunctions. -/
theorem card_sub {m ℓ : ℕ} (j : Fin m) :
    2 ^ (2 ^ ℓ) ≤ 2 * (subfns (fNec m ℓ) (blkNec m ℓ) j.castSucc).card := by
  classical
  set T : Finset ((Fin ℓ → Bool) → Bool) := Finset.univ.image clr with hT
  have h1 : 2 ^ (2 ^ ℓ) ≤ (T ×ˢ (Finset.univ : Finset Bool)).card := by
    have hc : (Finset.univ : Finset ((Fin ℓ → Bool) → Bool)).card = 2 ^ (2 ^ ℓ) := by simp
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun d => (clr d, d (fun _ => false)))
    · intro d _
      simp [hT]
    · intro d1 _ d2 _ h
      simp only [Prod.mk.injEq] at h
      funext a
      by_cases ha : a = fun _ => false
      · subst ha; exact h.2
      · have := congrFun h.1 a
        simpa [clr, ha] using this
  have h2 : T.card ≤ (subfns (fNec m ℓ) (blkNec m ℓ) j.castSucc).card := by
    apply Finset.card_le_card_of_injOn
      (fun d' => fun x : Fin (m * ℓ + 2 ^ ℓ) → Bool => d' (fun t => x (enc m ℓ (Sum.inl (j, t)))))
    · intro d' hd'
      simp only [hT, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hd'
      obtain ⟨d, rfl⟩ := hd'
      simp only [subfns, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨mk (fun _ _ => false) (clr d), funext fun x => sub_eq j d x⟩
    · intro d1 _ d2 _ h
      funext a
      have := congrFun h (mk (fun _ t => a t) (fun _ => false))
      simpa using this
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
  omega

theorem update_mk_inl {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool)
    (j : Fin m) (t : Fin ℓ) (b : Bool) :
    Function.update (mk A D) (enc m ℓ (Sum.inl (j, t))) b =
      mk (fun j' t' => if j' = j ∧ t' = t then b else A j' t') D := by
  funext i
  obtain ⟨v, rfl⟩ := (enc m ℓ).surjective i
  rcases v with ⟨j', t'⟩ | a
  · by_cases h : j' = j ∧ t' = t
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Function.update_of_ne (by
        intro e; exact h (by simpa using (enc m ℓ).injective e))]
      simp [h]
  · rw [Function.update_of_ne (by intro e; simpa using (enc m ℓ).injective e)]
    simp

theorem update_mk_inr {m ℓ : ℕ} (A : Fin m → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → Bool)
    (a : Fin ℓ → Bool) (b : Bool) :
    Function.update (mk A D) (enc m ℓ (Sum.inr a)) b = mk A (Function.update D a b) := by
  funext i
  obtain ⟨v, rfl⟩ := (enc m ℓ).surjective i
  rcases v with ⟨j', t'⟩ | a'
  · rw [Function.update_of_ne (by intro e; simpa using (enc m ℓ).injective e)]
    simp
  · by_cases h : a' = a
    · subst h; simp
    · rw [Function.update_of_ne (by intro e; exact h (by simpa using (enc m ℓ).injective e))]
      simp [Function.update_of_ne h]

/-- Every block holds an input `fNec` depends on (`ℓ ≥ 1`, `m ≥ 1`). -/
theorem dep {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (J : Fin (m + 1)) :
    ∃ i, blkNec m ℓ i = J ∧ ∃ x : Fin (m * ℓ + 2 ^ ℓ) → Bool,
      fNec m ℓ (Function.update x i true) ≠ fNec m ℓ (Function.update x i false) := by
  induction J using Fin.lastCases with
  | cast j =>
    let t0 : Fin ℓ := ⟨0, hℓ⟩
    let e : Fin ℓ → Bool := fun t => decide (t = t0)
    refine ⟨enc m ℓ (Sum.inl (j, t0)), blk_inl _ _ _ _,
      mk (fun _ _ => false) (fun a => decide (a = e)), ?_⟩
    rw [update_mk_inl, update_mk_inl, fNec_mk, fNec_mk]
    have hT : decide (∃ j', decide ((fun t' => if j' = j ∧ t' = t0 then true else false) = e)
        = true) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨j, funext fun t => by by_cases ht : t = t0 <;> simp [e, ht]⟩
    have hF : decide (∃ j', decide ((fun t' => if j' = j ∧ t' = t0 then false else false) = e)
        = true) = false := by
      simp only [decide_eq_false_iff_not, not_exists, decide_eq_true_eq]
      intro j' h
      have := congrFun h t0
      simp [e] at this
    rw [hT, hF]; decide
  | last =>
    refine ⟨enc m ℓ (Sum.inr (fun _ => false)), blk_inr _ _ _,
      mk (fun _ _ => false) (fun _ => false), ?_⟩
    rw [update_mk_inr, update_mk_inr, fNec_mk, fNec_mk]
    have hT : decide (∃ j : Fin m, Function.update (fun _ : Fin ℓ → Bool => false)
        (fun _ => false) true ((fun _ _ => false : Fin m → Fin ℓ → Bool) j) = true) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨⟨0, hm⟩, by simp⟩
    rw [hT]; simp

/-- Nečiporuk's sum for `fNec` is at least `m (2^ℓ - 1)`. -/
theorem sum_ge {m ℓ : ℕ} :
    ((m * (2 ^ ℓ - 1) : ℕ) : ℝ) ≤
      ∑ J, Real.logb 2 ((subfns (fNec m ℓ) (blkNec m ℓ) J).card) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : 0 ≤ Real.logb 2 ((subfns (fNec m ℓ) (blkNec m ℓ) (Fin.last m)).card) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Finset.card_pos.2 (Finset.univ_nonempty.image _)
  have hj : ∀ j : Fin m, (((2 ^ ℓ - 1 : ℕ)) : ℝ) ≤
      Real.logb 2 ((subfns (fNec m ℓ) (blkNec m ℓ) j.castSucc).card) := by
    intro j
    have hc := card_sub (m := m) (ℓ := ℓ) j
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have h2 : 2 ^ (2 ^ ℓ - 1) ≤ (subfns (fNec m ℓ) (blkNec m ℓ) j.castSucc).card := by
      have : 2 ^ (2 ^ ℓ) = 2 * 2 ^ (2 ^ ℓ - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    calc (((2 ^ ℓ - 1 : ℕ)) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 ^ ℓ - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ _ := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          exact_mod_cast h2
  calc ((m * (2 ^ ℓ - 1) : ℕ) : ℝ) = ∑ _j : Fin m, (((2 ^ ℓ - 1 : ℕ)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ∑ j : Fin m, Real.logb 2 ((subfns (fNec m ℓ) (blkNec m ℓ) j.castSucc).card) :=
        Finset.sum_le_sum fun j _ => hj j
    _ ≤ _ := le_add_of_nonneg_right hlast

/-- Formula floor for `fNec`: `m (2^ℓ - 1) ≤ 2 L`. -/
theorem floor_fNec {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (s : ℕ)
    (hs : HasLeafSize (m * ℓ + 2 ^ ℓ) (fNec m ℓ) s) : m * (2 ^ ℓ - 1) ≤ 2 * s := by
  have h := neciporuk_half (fNec m ℓ) (blkNec m ℓ) (dep hℓ hm) s hs
  have h2 := sum_ge (m := m) (ℓ := ℓ)
  have := h2.trans h
  exact_mod_cast this

/-- With `ℓ = 2^r` and `m = 2^(ℓ - r)` the input count is `2^(ℓ + 1)`. -/
theorem size_eq (r : ℕ) : 2 ^ (2 ^ r - r) * 2 ^ r + 2 ^ (2 ^ r) = 2 ^ (2 ^ r + 1) := by
  have hr : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  rw [← pow_add, Nat.sub_add_cancel hr, pow_succ]; ring

/-- The explicit `n² / log n` floor: for `n = 2^(2^r+1)` inputs (`log₂ n = 2^r + 1`), every de
Morgan formula for `fNec` has at least `n² / (16 log₂ n)` leaves. -/
theorem floor_nlogn (r s : ℕ)
    (hs : HasLeafSize (2 ^ (2 ^ r - r) * 2 ^ r + 2 ^ (2 ^ r)) (fNec (2 ^ (2 ^ r - r)) (2 ^ r)) s) :
    (2 ^ (2 ^ r - r) * 2 ^ r + 2 ^ (2 ^ r)) ^ 2 ≤ 16 * (2 ^ r + 1) * s := by
  have hl : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h := floor_fNec hl Nat.one_le_two_pow s hs
  have hr : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  have hmℓ : 2 ^ (2 ^ r - r) * 2 ^ r = 2 ^ (2 ^ r) := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hX : 2 ≤ 2 ^ (2 ^ r) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hl
  rw [hmℓ]
  obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ (2 ^ r) = Y + 1 := ⟨2 ^ (2 ^ r) - 1, by omega⟩
  have hYp : 1 ≤ Y := by omega
  have h' : (Y + 1) * Y ≤ 2 * 2 ^ r * s := by
    have := Nat.mul_le_mul_right (2 ^ r) h
    calc (Y + 1) * Y = 2 ^ (2 ^ r - r) * 2 ^ r * (2 ^ (2 ^ r) - 1) := by rw [hmℓ, hY]; simp
      _ = 2 ^ (2 ^ r - r) * (2 ^ (2 ^ r) - 1) * 2 ^ r := by ring
      _ ≤ 2 * s * 2 ^ r := this
      _ = 2 * 2 ^ r * s := by ring
  rw [hY]
  nlinarith

end PEqualNP.Scratch.Neciporuk

#print axioms PEqualNP.Scratch.Neciporuk.floor_nlogn
