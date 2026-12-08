import Mathlib
import PEqualNP.Defs.UniformTemplate

/-! Generic mask and digit lemmas: copied from the merged proof PEqualNP/Outside/L_meta_115957.lean. -/

namespace OGSig

open PEqualNP.UniformTemplate

-- Part 1: Bitmask algebra for maskOf

lemma testBit_maskOf_aux (l : List ℕ) (p : ℕ → Bool) (acc : ℕ) (t : ℕ) :
    (l.foldl (fun a s => if p s then a ||| (1 <<< s) else a) acc).testBit t =
      (acc.testBit t || (t ∈ l && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases htx : t = x
      · subst htx; simp [hpx]
      · have hbf : (decide (x ≤ t) && (1 : ℕ).testBit (t - x)) = false := by
          by_cases hle : x ≤ t
          · have hne0 : t - x ≠ 0 := by omega
            have h0 : (1 : ℕ).testBit (t - x) = false := by
              have : 2 ≤ 2 ^ (t - x) := Nat.le_self_pow hne0 2
              exact Nat.testBit_lt_two_pow (by omega)
            simp [hle, h0]
          · simp [hle]
        simp [htx, hbf]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases htx : t = x
      · subst htx; simp [hpxf]
      · simp [htx]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range]

lemma maskOf_congr (N : ℕ) (p q : ℕ → Bool) (h : ∀ t < N, p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

lemma maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma testBit_two_pow_sub_one (N t : ℕ) :
    (2 ^ N - 1).testBit t = decide (t < N) :=
  Nat.testBit_two_pow_sub_one N t

lemma maskOf_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma maskOf_const_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t; rw [testBit_maskOf]; simp

lemma maskOf_const_true (N : ℕ) : maskOf N (fun _ => true) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t; rw [testBit_maskOf, testBit_two_pow_sub_one]; simp

lemma setDig_lt_sq (n t a v : ℕ) (ht : t < n ^ 2) (ha : a = 1 ∨ a = 2) (hv : v < n) :
    setDig n t a v < n ^ 2 := by
  have hn : 0 < n := by omega
  rcases ha with rfl | rfl
  · simp only [setDig, dig, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    have hdm := Nat.div_add_mod t n
    rw [mul_comm] at hdm
    have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
    have hmul : (t / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hdiv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [sq]
    omega
  · simp only [setDig, dig, show 2 - 1 = 1 from rfl, pow_one]
    have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
    have hmod_div : (t / n) % n = t / n := Nat.mod_eq_of_lt hdiv
    rw [hmod_div]
    have hdm := Nat.div_add_mod t n
    rw [mul_comm] at hdm
    have hmod : t % n < n := Nat.mod_lt t hn
    have hmul : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [sq]
    omega

lemma dig_setDig_1_1 (n t v : ℕ) (_ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t % n + v = v + n * (t / n) := by omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

lemma dig_setDig_1_2 (n t v : ℕ) (_ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 2 = dig n t 2 := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, mul_one, show 2 - 1 = 1 from rfl, pow_one]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t % n + v = v + n * (t / n) := by omega
  rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]

lemma dig_setDig_2_1 (n t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 1 = dig n t 1 := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, show 2 - 1 = 1 from rfl, pow_one]
  have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  rw [Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t / n * n + v * n = t % n + n * v := by
    rw [mul_comm (t / n) n, mul_comm v n]; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_mod]

lemma dig_setDig_2_2 (n t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 2 = v := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, show 2 - 1 = 1 from rfl, pow_one]
  have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  rw [Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod t n
  have hmod : t % n < n := Nat.mod_lt t hn
  have hsub : t - t / n * n + v * n = t % n + n * v := by
    rw [mul_comm (t / n) n, mul_comm v n]; omega
  rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hmod, zero_add, Nat.mod_eq_of_lt hv]

lemma dig_lt (n t a : ℕ) (hn : 0 < n) : dig n t a < n :=
  Nat.mod_lt _ hn

lemma ex_maskOf_eq (n a : ℕ) (ha : a = 1 ∨ a = 2) (p : ℕ → Bool) :
    maskOf (n ^ 2) (fun idx => (List.range n).any fun v => (maskOf (n ^ 2) p).testBit (setDig n idx a v)) =
      maskOf (n ^ 2) (fun idx => (List.range n).any fun v => p (setDig n idx a v)) := by
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩
  · rw [testBit_maskOf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, hv, h.2⟩
  · refine ⟨v, hv, ?_⟩
    rw [testBit_maskOf, decide_eq_true (setDig_lt_sq n idx a v hidx ha hv), Bool.true_and]
    exact h

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

def F (m n t d : ℕ) : Bool :=
  (List.range n).any fun v => (List.range n).any fun u =>
    (decide (u = t) && adj m u v) && decide (v + d = t)

lemma ex1_step (n m t d : ℕ) :
    maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun i => (decide (dig n i 1 = t) && adj m (dig n i 1) (dig n i 2)) &&
        decide (dig n i 2 + d = t))).testBit (setDig n idx 1 v)) =
    maskOf (n ^ 2) (fun idx => (List.range n).any fun u =>
      (decide (u = t) && adj m u (dig n idx 2)) && decide (dig n idx 2 + d = t)) := by
  rw [ex_maskOf_eq n 1 (Or.inl rfl)]
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨u, hu, h⟩
  · rw [dig_setDig_1_1 n idx u hidx hu, dig_setDig_1_2 n idx u hidx hu] at h
    exact ⟨u, hu, h⟩
  · refine ⟨u, hu, ?_⟩
    rwa [dig_setDig_1_1 n idx u hidx hu, dig_setDig_1_2 n idx u hidx hu]

lemma ex2_step (n m t d : ℕ) :
    maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun i => (List.range n).any fun u =>
        (decide (u = t) && adj m u (dig n i 2)) && decide (dig n i 2 + d = t))).testBit
          (setDig n idx 2 v)) =
    maskOf (n ^ 2) (fun _ => F m n t d) := by
  rw [ex_maskOf_eq n 2 (Or.inr rfl)]
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [F, List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩
  · rw [dig_setDig_2_2 n idx v hidx hv] at h
    exact ⟨v, hv, h⟩
  · refine ⟨v, hv, ?_⟩
    rwa [dig_setDig_2_2 n idx v hidx hv]


lemma iter_succ' (n r m : ℕ) (rules : List Rule) :
    ∀ k s, iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _; rw [ih]; rfl


lemma F_iff (m n t d : ℕ) (ht : t < n) :
    F m n t d = true ↔ d ≤ t ∧ adj m (t - d) t = true := by
  simp only [F, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, u, hu, ⟨rfl, hadj⟩, hvd⟩
    refine ⟨by omega, ?_⟩
    rw [show u - d = v by omega, adj_symm]; exact hadj
  · rintro ⟨hdt, hadj⟩
    refine ⟨t - d, by omega, t, ht, ⟨rfl, ?_⟩, by omega⟩
    rw [adj_symm]; exact hadj

lemma mask_const (N : ℕ) (b : Bool) : maskOf N (fun _ => b) = if b = true then 2 ^ N - 1 else 0 := by
  cases b
  · simpa using maskOf_const_false N
  · simpa using maskOf_const_true N


/-! ## The rule list for a bandwidth bound w (21 + 4 w rules)

1-11: stepper (SEEN, CUR), as in L_meta_115957. 12-13: CUR copied to x2. 13+e (e = 1..w): CUR(x2)
delayed e rounds. 14+w: E. 15+w: CUR(x1) and E. For e = 1..w, three rules ending at 15+w+3e: the
closed sentence "CUR(x1), E(x1,x2), x2 is e back". Tail (B = 15+4w): B+2 = js, B+6 = je. -/

def fixedR : ℕ → Rule
  | 1 => .prev 11 | 2 => .not 1 | 3 => .eq 1 2 | 4 => .and 2 3 | 5 => .ex 1 4 | 6 => .lt 2 1
  | 7 => .and 5 6 | 8 => .ex 2 7 | 9 => .not 8 | 10 => .and 2 9 | 11 => .or 1 10 | 12 => .and 10 3
  | _ => .ex 1 12

def tailR (B : ℕ) : ℕ → Rule
  | 1 => .eq 1 1 | 2 => .prev (B + 1) | 3 => .not 11 | 4 => .ex 1 (B + 3) | 5 => .not (B + 4)
  | _ => .prev (B + 5)

def ruleN (w q : ℕ) : Rule :=
  if q ≤ 13 then fixedR q
  else if q ≤ 13 + w then .prev (q - 1)
  else if q = 14 + w then .E 1 2
  else if q = 15 + w then .and 10 (14 + w)
  else if q ≤ 15 + 4 * w then
    (if (q - 16 - w) % 3 = 0 then .and (15 + w) (14 + (q - 16 - w) / 3)
     else if (q - 16 - w) % 3 = 1 then .ex 1 (q - 1) else .ex 2 (q - 1))
  else tailR (15 + 4 * w) (q - (15 + 4 * w))

def rulesW (w : ℕ) : List Rule := (List.range (21 + 4 * w)).map fun k => ruleN w (k + 1)

def fixedV (n t : ℕ) : ℕ → ℕ
  | 1 => maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t))
  | 2 => maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t))
  | 3 => maskOf (n ^ 2) (fun idx => dig n idx 1 == dig n idx 2)
  | 4 => maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t) && (dig n idx 1 == dig n idx 2))
  | 5 => maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t))
  | 6 => maskOf (n ^ 2) (fun idx => decide (dig n idx 2 < dig n idx 1))
  | 7 => maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t) && decide (dig n idx 2 < dig n idx 1))
  | 8 => maskOf (n ^ 2) (fun idx => decide (t < dig n idx 1))
  | 9 => maskOf (n ^ 2) (fun idx => !decide (t < dig n idx 1))
  | 10 => maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t))
  | 11 => maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t + 1))
  | 12 => maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && (dig n idx 1 == dig n idx 2))
  | _ => maskOf (n ^ 2) (fun idx => decide (dig n idx 2 = t))

def tailV (n t : ℕ) : ℕ → ℕ
  | 1 => maskOf (n ^ 2) (fun idx => dig n idx 1 == dig n idx 1)
  | 2 => maskOf (n ^ 2) (fun _ => decide (1 ≤ t))
  | 3 => maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t + 1))
  | 4 => maskOf (n ^ 2) (fun _ => decide (t + 1 < n))
  | 5 => maskOf (n ^ 2) (fun _ => !decide (t + 1 < n))
  | _ => maskOf (n ^ 2) (fun _ => decide (n ≤ t ∧ 1 ≤ t))

def tripV (n m t e r : ℕ) : ℕ :=
  if r = 0 then maskOf (n ^ 2) (fun i => (decide (dig n i 1 = t) && adj m (dig n i 1) (dig n i 2)) &&
    decide (dig n i 2 + e = t))
  else if r = 1 then maskOf (n ^ 2) (fun idx => (List.range n).any fun u =>
    (decide (u = t) && adj m u (dig n idx 2)) && decide (dig n idx 2 + e = t))
  else maskOf (n ^ 2) (fun _ => F m n t e)

def valN (n m t w q : ℕ) : ℕ :=
  if q ≤ 13 then fixedV n t q
  else if q ≤ 13 + w then maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + (q - 13) = t))
  else if q = 14 + w then maskOf (n ^ 2) (fun idx => adj m (dig n idx 1) (dig n idx 2))
  else if q = 15 + w then maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && adj m (dig n idx 1) (dig n idx 2))
  else if q ≤ 15 + 4 * w then tripV n m t ((q - 16 - w) / 3 + 1) ((q - 16 - w) % 3)
  else tailV n t (q - (15 + 4 * w))

def inv (n w t : ℕ) (s : List ℕ) : Prop :=
  getRel s 11 = maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t)) ∧
  (∀ q, 13 ≤ q → q ≤ 12 + w →
    getRel s q = maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + (q - 12) = t))) ∧
  getRel s (16 + 4 * w) = maskOf (n ^ 2) (fun _ => decide (1 ≤ t)) ∧
  getRel s (20 + 4 * w) = maskOf (n ^ 2) (fun _ => decide (n ≤ t ∧ 1 ≤ t))

lemma getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (l.map fun _ => 0)[i - 1]? with
  | none => rfl
  | some v =>
    have hv := List.mem_of_getElem? h
    simp at hv
    exact hv.2

lemma inv_zero (n w : ℕ) : inv n w 0 ((rulesW w).map fun _ => 0) := by
  refine ⟨?_, fun q h1 h2 => ?_, ?_, ?_⟩
  all_goals rw [getRel_zeros]; symm
  all_goals refine (maskOf_congr _ _ (fun _ => false) (fun _ _ => ?_)).trans (maskOf_const_false _)
  all_goals simp only [decide_eq_false_iff_not]; omega

lemma getRel_map_range (V : ℕ → ℕ) (k i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    getRel ((List.range k).map fun j => V (j + 1)) i = V i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  omega

lemma round_eq (n m : ℕ) (prv : List ℕ) (R : ℕ → Rule) (V : ℕ → ℕ) :
    ∀ L, (∀ q, 1 ≤ q → q ≤ L →
      evalRule n 2 m prv ((List.range (q - 1)).map fun j => V (j + 1)) (R q) = V q) →
    PEqualNP.UniformTemplate.round n 2 m ((List.range L).map fun k => R (k + 1)) prv =
      (List.range L).map fun k => V (k + 1) := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    have ih' := ih (fun q h1 h2 => h q h1 (by omega))
    unfold PEqualNP.UniformTemplate.round at ih' ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.foldl_append, ih']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have := h (L + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at this
    rw [this]

lemma fixed_step (n m t : ℕ) (hn : 0 < n) (prv cur : List ℕ)
    (h11 : getRel prv 11 = maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t)))
    (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ 13)
    (hc : ∀ i, 1 ≤ i → i < q → getRel cur i = fixedV n t i) :
    evalRule n 2 m prv cur (fixedR q) = fixedV n t q := by
  let v1 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t))
  let v2 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t))
  let v3 := maskOf (n ^ 2) (fun idx => dig n idx 1 == dig n idx 2)
  let v4 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t) && (dig n idx 1 == dig n idx 2))
  let v5 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t))
  let v6 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 < dig n idx 1))
  let v7 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t) && decide (dig n idx 2 < dig n idx 1))
  let v8 := maskOf (n ^ 2) (fun idx => decide (t < dig n idx 1))
  let v9 := maskOf (n ^ 2) (fun idx => !decide (t < dig n idx 1))
  let v10 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t))
  let v11 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t + 1))
  let v12 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && (dig n idx 1 == dig n idx 2))
  let v13 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 = t))
  have he5 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v4.testBit (setDig n idx 1 v)) = v5 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, hlt, heq⟩
      rw [dig_setDig_1_1 n idx v hidx hv] at hlt heq
      rw [dig_setDig_1_2 n idx v hidx hv] at heq
      rwa [heq] at hlt
    · intro hlt
      refine ⟨dig n idx 2, dig_lt n idx 2 hn, ?_⟩
      rw [dig_setDig_1_1 n idx _ hidx (dig_lt n idx 2 hn), dig_setDig_1_2 n idx _ hidx (dig_lt n idx 2 hn)]
      exact ⟨hlt, rfl⟩
  have he8 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v7.testBit (setDig n idx 2 v)) = v8 := by
    rw [ex_maskOf_eq n 2 (Or.inr rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rw [dig_setDig_2_2 n idx v hidx hv] at h1 h2
      rw [dig_setDig_2_1 n idx v hidx hv] at h2
      omega
    · intro hlt
      have ht_lt : t < n := lt_trans hlt (dig_lt n idx 1 hn)
      refine ⟨t, ht_lt, ?_⟩
      rw [dig_setDig_2_2 n idx t hidx ht_lt, dig_setDig_2_1 n idx t hidx ht_lt]
      omega
  have he10 : v2 &&& v9 = v10 := by
    rw [maskOf_and]
    refine maskOf_congr (n ^ 2) _ _ fun idx _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have he11 : v1 ||| v10 = v11 := by
    rw [maskOf_or]
    refine maskOf_congr (n ^ 2) _ _ fun idx _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have he13 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v12.testBit (setDig n idx 1 v)) = v13 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rw [dig_setDig_1_1 n idx v hidx hv] at h1 h2
      rw [dig_setDig_1_2 n idx v hidx hv] at h2
      omega
    · intro heq
      refine ⟨dig n idx 2, dig_lt n idx 2 hn, ?_⟩
      rw [dig_setDig_1_1 n idx _ hidx (dig_lt n idx 2 hn), dig_setDig_1_2 n idx _ hidx (dig_lt n idx 2 hn)]
      exact ⟨heq, rfl⟩
  interval_cases q
  · show getRel prv 11 = _; rw [h11]; rfl
  · show (2 ^ (n ^ 2) - 1) ^^^ getRel cur 1 = _
    rw [hc 1 le_rfl (by norm_num)]; exact maskOf_not _ _
  · rfl
  · show getRel cur 2 &&& getRel cur 3 = _
    rw [hc 2 (by norm_num) (by norm_num), hc 3 (by norm_num) (by norm_num)]; exact maskOf_and _ _ _
  · show maskOf (n ^ 2) (fun idx => (List.range n).any fun v => (getRel cur 4).testBit (setDig n idx 1 v)) = _
    rw [hc 4 (by norm_num) (by norm_num)]; exact he5
  · rfl
  · show getRel cur 5 &&& getRel cur 6 = _
    rw [hc 5 (by norm_num) (by norm_num), hc 6 (by norm_num) (by norm_num)]; exact maskOf_and _ _ _
  · show maskOf (n ^ 2) (fun idx => (List.range n).any fun v => (getRel cur 7).testBit (setDig n idx 2 v)) = _
    rw [hc 7 (by norm_num) (by norm_num)]; exact he8
  · show (2 ^ (n ^ 2) - 1) ^^^ getRel cur 8 = _
    rw [hc 8 (by norm_num) (by norm_num)]; exact maskOf_not _ _
  · show getRel cur 2 &&& getRel cur 9 = _
    rw [hc 2 (by norm_num) (by norm_num), hc 9 (by norm_num) (by norm_num)]; exact he10
  · show getRel cur 1 ||| getRel cur 10 = _
    rw [hc 1 (by norm_num) (by norm_num), hc 10 (by norm_num) (by norm_num)]; exact he11
  · show getRel cur 10 &&& getRel cur 3 = _
    rw [hc 10 (by norm_num) (by norm_num), hc 3 (by norm_num) (by norm_num)]; exact maskOf_and _ _ _
  · show maskOf (n ^ 2) (fun idx => (List.range n).any fun v => (getRel cur 12).testBit (setDig n idx 1 v)) = _
    rw [hc 12 (by norm_num) (by norm_num)]; exact he13

lemma valN_fixed (n m t w i : ℕ) (h : i ≤ 13) : valN n m t w i = fixedV n t i := by
  simp [valN, h]

lemma valN_delay (n m t w i : ℕ) (h1 : 13 < i) (h2 : i ≤ 13 + w) :
    valN n m t w i = maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + (i - 13) = t)) := by
  simp only [valN, if_neg (show ¬ i ≤ 13 by omega), if_pos h2]

lemma valN_EC (n m t w : ℕ) :
    valN n m t w (15 + w) = maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && adj m (dig n idx 1) (dig n idx 2)) := by
  simp only [valN, if_neg (show ¬ 15 + w ≤ 13 by omega), if_neg (show ¬ 15 + w ≤ 13 + w by omega),
    if_neg (show ¬ 15 + w = 14 + w by omega), ↓reduceIte]

lemma valN_trip (n m t w i : ℕ) (h1 : 16 + w ≤ i) (h2 : i ≤ 15 + 4 * w) :
    valN n m t w i = tripV n m t ((i - 16 - w) / 3 + 1) ((i - 16 - w) % 3) := by
  simp only [valN, if_neg (show ¬ i ≤ 13 by omega), if_neg (show ¬ i ≤ 13 + w by omega),
    if_neg (show ¬ i = 14 + w by omega), if_neg (show ¬ i = 15 + w by omega), if_pos h2]

lemma valN_tail (n m t w i : ℕ) (h1 : 15 + 4 * w < i) :
    valN n m t w i = tailV n t (i - (15 + 4 * w)) := by
  simp only [valN, if_neg (show ¬ i ≤ 13 by omega), if_neg (show ¬ i ≤ 13 + w by omega),
    if_neg (show ¬ i = 14 + w by omega), if_neg (show ¬ i = 15 + w by omega),
    if_neg (show ¬ i ≤ 15 + 4 * w by omega)]

lemma step_q (n m t w : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : inv n w t prv) (q : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 21 + 4 * w) :
    evalRule n 2 m prv ((List.range (q - 1)).map fun j => valN n m t w (j + 1)) (ruleN w q) =
      valN n m t w q := by
  obtain ⟨h11, hD, hS, hE⟩ := hinv
  have hc : ∀ i, 1 ≤ i → i ≤ q - 1 →
      getRel ((List.range (q - 1)).map fun j => valN n m t w (j + 1)) i = valN n m t w i :=
    fun i h1 h2 => getRel_map_range _ _ _ h1 h2
  generalize ((List.range (q - 1)).map fun j => valN n m t w (j + 1)) = cur at hc
  by_cases hA : q ≤ 13
  · rw [valN_fixed n m t w q hA, show ruleN w q = fixedR q by simp [ruleN, hA]]
    exact fixed_step n m t hn prv cur h11 q hq1 hA
      (fun i h1 h2 => by rw [hc i h1 (by omega), valN_fixed n m t w i (by omega)])
  by_cases hB : q ≤ 13 + w
  · rw [valN_delay n m t w q (by omega) hB,
      show ruleN w q = .prev (q - 1) by simp only [ruleN, if_neg hA, if_pos hB]]
    show getRel prv (q - 1) = _
    rw [hD (q - 1) (by omega) (by omega)]
    refine maskOf_congr _ _ _ fun _ _ => ?_
    rw [show q - 1 - 12 = q - 13 by omega]
  by_cases hC : q = 14 + w
  · subst hC
    simp only [valN, ruleN, if_neg hA, if_neg hB, if_pos rfl]
    rfl
  by_cases hD' : q = 15 + w
  · subst hD'
    rw [valN_EC, show ruleN w (15 + w) = .and 10 (14 + w) by
      simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, ↓reduceIte]]
    show getRel cur 10 &&& getRel cur (14 + w) = _
    rw [hc 10 (by norm_num) (by omega), hc (14 + w) (by omega) (by omega),
      valN_fixed n m t w 10 (by norm_num)]
    simp only [valN, if_neg (show ¬ 14 + w ≤ 13 by omega), if_neg (show ¬ 14 + w ≤ 13 + w by omega),
      ↓reduceIte]
    exact maskOf_and _ _ _
  by_cases hT : q ≤ 15 + 4 * w
  · rw [valN_trip n m t w q (by omega) hT]
    have hr : ruleN w q = (if (q - 16 - w) % 3 = 0 then .and (15 + w) (14 + (q - 16 - w) / 3)
        else if (q - 16 - w) % 3 = 1 then .ex 1 (q - 1) else .ex 2 (q - 1)) := by
      simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, if_neg hD', if_pos hT]
    rw [hr]
    rcases (by omega : (q - 16 - w) % 3 = 0 ∨ (q - 16 - w) % 3 = 1 ∨ (q - 16 - w) % 3 = 2) with h0 | h1 | h2
    · simp only [h0, if_pos rfl, tripV]
      show getRel cur (15 + w) &&& getRel cur (14 + (q - 16 - w) / 3) = _
      rw [hc (15 + w) (by omega) (by omega), hc (14 + (q - 16 - w) / 3) (by omega) (by omega),
        valN_EC, valN_delay n m t w _ (by omega) (by omega), maskOf_and]
      refine maskOf_congr _ _ _ fun _ _ => ?_
      rw [show 14 + (q - 16 - w) / 3 - 13 = (q - 16 - w) / 3 + 1 by omega]
    · simp only [h1, if_neg (show ¬ (1 : ℕ) = 0 by omega), if_pos rfl, tripV]
      show maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
        (getRel cur (q - 1)).testBit (setDig n idx 1 v)) = _
      rw [hc (q - 1) (by omega) le_rfl, valN_trip n m t w (q - 1) (by omega) (by omega),
        show (q - 1 - 16 - w) % 3 = 0 by omega, show (q - 1 - 16 - w) / 3 = (q - 16 - w) / 3 by omega]
      simp only [tripV, if_pos rfl]
      exact ex1_step n m t _
    · simp only [h2, if_neg (show ¬ (2 : ℕ) = 0 by omega), if_neg (show ¬ (2 : ℕ) = 1 by omega), tripV]
      show maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
        (getRel cur (q - 1)).testBit (setDig n idx 2 v)) = _
      rw [hc (q - 1) (by omega) le_rfl, valN_trip n m t w (q - 1) (by omega) (by omega),
        show (q - 1 - 16 - w) % 3 = 1 by omega, show (q - 1 - 16 - w) / 3 = (q - 16 - w) / 3 by omega]
      simp only [tripV, if_neg (show ¬ (1 : ℕ) = 0 by omega), if_pos rfl]
      exact ex2_step n m t _
  · rw [valN_tail n m t w q (by omega),
      show ruleN w q = tailR (15 + 4 * w) (q - (15 + 4 * w)) by
        simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, if_neg hD', if_neg hT]]
    obtain ⟨j, rfl⟩ : ∃ j, q = 15 + 4 * w + j := ⟨q - (15 + 4 * w), by omega⟩
    rw [show 15 + 4 * w + j - (15 + 4 * w) = j by omega]
    have hj1 : 1 ≤ j := by omega
    have hj6 : j ≤ 6 := by omega
    interval_cases j
    · rfl
    · show getRel prv (15 + 4 * w + 1) = _
      rw [show 15 + 4 * w + 1 = 16 + 4 * w by omega, hS]; rfl
    · show (2 ^ (n ^ 2) - 1) ^^^ getRel cur 11 = _
      rw [hc 11 (by norm_num) (by omega), valN_fixed n m t w 11 (by norm_num)]
      exact maskOf_not _ _
    · show maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
        (getRel cur (15 + 4 * w + 3)).testBit (setDig n idx 1 v)) = _
      rw [hc _ (by omega) (by omega), valN_tail n m t w _ (by omega),
        show 15 + 4 * w + 3 - (15 + 4 * w) = 3 by omega]
      show maskOf (n ^ 2) (fun idx => (List.range n).any fun v =>
        (maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t + 1))).testBit (setDig n idx 1 v)) =
        maskOf (n ^ 2) (fun _ => decide (t + 1 < n))
      rw [ex_maskOf_eq n 1 (Or.inl rfl)]
      refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [dig_setDig_1_1 n idx v hidx hv] at h
        omega
      · intro h
        refine ⟨t + 1, h, ?_⟩
        rw [dig_setDig_1_1 n idx (t + 1) hidx h]
        omega
    · show (2 ^ (n ^ 2) - 1) ^^^ getRel cur (15 + 4 * w + 4) = _
      rw [hc _ (by omega) (by omega), valN_tail n m t w _ (by omega),
        show 15 + 4 * w + 4 - (15 + 4 * w) = 4 by omega]
      exact maskOf_not _ _
    · show getRel prv (15 + 4 * w + 5) = _
      rw [show 15 + 4 * w + 5 = 20 + 4 * w by omega, hE]; rfl

lemma round_val (n m t w : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : inv n w t prv) :
    PEqualNP.UniformTemplate.round n 2 m (rulesW w) prv =
      (List.range (21 + 4 * w)).map fun k => valN n m t w (k + 1) :=
  round_eq n m prv (ruleN w) (valN n m t w) (21 + 4 * w)
    (fun q h1 h2 => step_q n m t w hn prv hinv q h1 h2)

lemma getRel_round (n m t w : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : inv n w t prv) (q : ℕ)
    (h1 : 1 ≤ q) (h2 : q ≤ 21 + 4 * w) :
    getRel (PEqualNP.UniformTemplate.round n 2 m (rulesW w) prv) q = valN n m t w q := by
  rw [round_val n m t w hn prv hinv]
  exact getRel_map_range _ _ _ h1 h2

lemma inv_succ (n m t w : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : inv n w t prv) :
    inv n w (t + 1) (PEqualNP.UniformTemplate.round n 2 m (rulesW w) prv) := by
  refine ⟨?_, fun q h1 h2 => ?_, ?_, ?_⟩
  · rw [getRel_round n m t w hn prv hinv 11 (by norm_num) (by omega), valN_fixed n m t w 11 (by norm_num)]
    rfl
  · rw [getRel_round n m t w hn prv hinv q (by omega) (by omega)]
    by_cases h13 : q = 13
    · subst h13
      rw [valN_fixed n m t w 13 le_rfl]
      show maskOf _ _ = _
      refine maskOf_congr _ _ _ fun _ _ => ?_
      simp only [decide_eq_decide]; omega
    · rw [valN_delay n m t w q (by omega) (by omega)]
      refine maskOf_congr _ _ _ fun _ _ => ?_
      simp only [decide_eq_decide]; omega
  · rw [getRel_round n m t w hn prv hinv _ (by omega) (by omega), valN_tail n m t w _ (by omega),
      show 16 + 4 * w - (15 + 4 * w) = 1 by omega]
    show maskOf _ _ = _
    refine maskOf_congr _ _ _ fun _ _ => ?_
    simp
  · rw [getRel_round n m t w hn prv hinv _ (by omega) (by omega), valN_tail n m t w _ (by omega),
      show 20 + 4 * w - (15 + 4 * w) = 5 by omega]
    show maskOf _ _ = _
    refine maskOf_congr _ _ _ fun _ _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

lemma iter_inv (n m w : ℕ) (hn : 0 < n) :
    ∀ k t s, inv n w t s → inv n w (t + k) (iter n 2 m (rulesW w) k s) := by
  intro k
  induction k with
  | zero => intro t s hs; exact hs
  | succ k ih =>
    intro t s hs
    have := ih (t + 1) _ (inv_succ n m t w hn s hs)
    rw [show t + 1 + k = t + (k + 1) by omega] at this
    exact this

lemma wf_of (r d : ℕ) (o : Bool) : ∀ (l : List Rule) (j : ℕ),
    (∀ k, k < l.length → wfAux r d o (j + k) [l.getD k (.eq 1 1)] = true) → wfAux r d o j l = true := by
  intro l
  induction l with
  | nil => intro j _; rfl
  | cons a l ih =>
    intro j h
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero, wfAux, Bool.and_true] at h0
    simp only [wfAux]
    rw [h0, Bool.true_and]
    refine ih (j + 1) (fun k hk => ?_)
    have := h (k + 1) (by simp; omega)
    rw [List.getD_cons_succ, show j + (k + 1) = j + 1 + k by omega] at this
    exact this

lemma wf_q (w q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 21 + 4 * w) :
    wfAux 2 (21 + 4 * w) true (q - 1) [ruleN w q] = true := by
  by_cases hA : q ≤ 13
  · rw [show ruleN w q = fixedR q by simp [ruleN, hA]]
    interval_cases q <;> simp [wfAux, fixedR] <;> omega
  by_cases hB : q ≤ 13 + w
  · rw [show ruleN w q = .prev (q - 1) by simp only [ruleN, if_neg hA, if_pos hB]]
    simp [wfAux]; omega
  by_cases hC : q = 14 + w
  · rw [show ruleN w q = .E 1 2 by simp only [ruleN, if_neg hA, if_neg hB, if_pos hC]]
    simp [wfAux]
  by_cases hD : q = 15 + w
  · rw [show ruleN w q = .and 10 (14 + w) by simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, if_pos hD]]
    simp [wfAux]; omega
  by_cases hT : q ≤ 15 + 4 * w
  · have hr : ruleN w q = (if (q - 16 - w) % 3 = 0 then .and (15 + w) (14 + (q - 16 - w) / 3)
        else if (q - 16 - w) % 3 = 1 then .ex 1 (q - 1) else .ex 2 (q - 1)) := by
      simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, if_neg hD, if_pos hT]
    rw [hr]
    split_ifs <;> simp [wfAux] <;> omega
  · rw [show ruleN w q = tailR (15 + 4 * w) (q - (15 + 4 * w)) by
      simp only [ruleN, if_neg hA, if_neg hB, if_neg hC, if_neg hD, if_neg hT]]
    obtain ⟨j, rfl⟩ : ∃ j, q = 15 + 4 * w + j := ⟨q - (15 + 4 * w), by omega⟩
    rw [show 15 + 4 * w + j - (15 + 4 * w) = j by omega]
    have hj1 : 1 ≤ j := by omega
    have hj6 : j ≤ 6 := by omega
    interval_cases j <;> simp [wfAux, tailR] <;> omega

lemma wf_rules (w : ℕ) : WellFormed 2 true (rulesW w) = true := by
  unfold WellFormed
  have hl : (rulesW w).length = 21 + 4 * w := by simp [rulesW]
  rw [hl]
  simp only [rulesW, List.isEmpty_iff, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, wf_of _ _ _ _ 0 (fun k hk => ?_)⟩
  rotate_left
  · simp only [List.length_map, List.length_range] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, zero_add]
    have := wf_q w (k + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  rw [show 21 + 4 * w = (20 + 4 * w) + 1 by omega, List.range_succ]
  simp

theorem main : ∀ w : Nat, ∃ (P : List Rule) (j : Nat → Nat) (js je d : Nat),
    WellFormed 2 true P = true ∧ (∀ e : Nat, 1 ≤ e → e ≤ w → 1 ≤ j e ∧ j e ≤ P.length) ∧
    1 ≤ js ∧ js ≤ P.length ∧ 1 ≤ je ∧ je ≤ P.length ∧
    ∀ n m : Nat, 1 ≤ n →
      (∀ t e : Nat, t < n → 1 ≤ e → e ≤ w →
        getRel (iter n 2 m P (t + d) (P.map fun _ => 0)) (j e) =
          (if e ≤ t ∧ adj m (t - e) t = true then 2 ^ (n ^ 2) - 1 else 0)) ∧
      (∀ k : Nat, getRel (iter n 2 m P k (P.map fun _ => 0)) js =
        (if d + 1 ≤ k then 2 ^ (n ^ 2) - 1 else 0)) ∧
      (∀ k : Nat, getRel (iter n 2 m P k (P.map fun _ => 0)) je =
        (if n + d ≤ k then 2 ^ (n ^ 2) - 1 else 0)) := by
  intro w
  have hl : (rulesW w).length = 21 + 4 * w := by simp [rulesW]
  refine ⟨rulesW w, fun e => 15 + w + 3 * e, 17 + 4 * w, 21 + 4 * w, 1, wf_rules w,
    fun e h1 h2 => ⟨by show 1 ≤ 15 + w + 3 * e; omega,
      by show 15 + w + 3 * e ≤ (rulesW w).length; rw [hl]; omega⟩, by omega, by rw [hl]; omega,
    by omega, by rw [hl],
    fun n m hn1 => ?_⟩
  have hn : 0 < n := by omega
  have hinv : ∀ t, inv n w t (iter n 2 m (rulesW w) t ((rulesW w).map fun _ => 0)) := by
    intro t
    have := iter_inv n m w hn t 0 _ (inv_zero n w)
    rwa [zero_add] at this
  refine ⟨fun t e ht h1 h2 => ?_, fun k => ?_, fun k => ?_⟩
  · show getRel (iter n 2 m (rulesW w) (t + 1) ((rulesW w).map fun _ => 0)) (15 + w + 3 * e) = _
    rw [iter_succ', getRel_round n m t w hn _ (hinv t) _ (by omega) (by omega),
      valN_trip n m t w _ (by omega) (by omega),
      show (15 + w + 3 * e - 16 - w) % 3 = 2 by omega, show (15 + w + 3 * e - 16 - w) / 3 + 1 = e by omega]
    simp only [tripV, if_neg (show ¬ (2 : ℕ) = 0 by omega), if_neg (show ¬ (2 : ℕ) = 1 by omega)]
    rw [mask_const]
    by_cases hF : F m n t e = true
    · rw [if_pos hF, if_pos ((F_iff m n t e ht).1 hF)]
    · rw [if_neg hF, if_neg (fun h' => hF ((F_iff m n t e ht).2 h'))]
  · cases k with
    | zero => rw [show iter n 2 m (rulesW w) 0 ((rulesW w).map fun _ => 0) = (rulesW w).map fun _ => 0 from rfl,
        getRel_zeros]; simp
    | succ t =>
      rw [iter_succ', getRel_round n m t w hn _ (hinv t) _ (by omega) (by omega),
        valN_tail n m t w _ (by omega), show 17 + 4 * w - (15 + 4 * w) = 2 by omega]
      show maskOf _ (fun _ => decide (1 ≤ t)) = _
      rw [mask_const]
      by_cases h : 1 ≤ t
      · rw [if_pos (by simpa using h), if_pos (by omega)]
      · rw [if_neg (by simpa using h), if_neg (by omega)]
  · cases k with
    | zero => rw [show iter n 2 m (rulesW w) 0 ((rulesW w).map fun _ => 0) = (rulesW w).map fun _ => 0 from rfl,
        getRel_zeros]; rw [if_neg (by omega)]
    | succ t =>
      rw [iter_succ', getRel_round n m t w hn _ (hinv t) _ (by omega) (by omega),
        valN_tail n m t w _ (by omega), show 21 + 4 * w - (15 + 4 * w) = 6 by omega]
      show maskOf _ (fun _ => decide (n ≤ t ∧ 1 ≤ t)) = _
      rw [mask_const]
      by_cases h : n ≤ t
      · rw [if_pos (by simp; omega), if_pos (by omega)]
      · rw [if_neg (by simp; omega), if_neg (by omega)]
end OGSig
