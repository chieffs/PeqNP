import Mathlib
import PEqualNP.Defs.UniformTemplate

/-! Generic mask and digit lemmas: copied from the merged proof PEqualNP/Outside/L_meta_115957.lean. -/

namespace OGBack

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

/-! ## The rule list: a stepper (rules 1-11, as in L_meta_115957), the current vertex copied to
x2 (13) and delayed by PREV (14-16), and for d = 1, 2, 3 the closed sentence
"exists x1 x2: CUR(x1), E(x1, x2), x2 is the vertex d rounds back" (21, 24, 27). -/

def myRules : List Rule := [
  .prev 11,      -- 1: prev SEEN(x1)
  .not 1,        -- 2
  .eq 1 2,       -- 3: x1 = x2
  .and 2 3,      -- 4
  .ex 1 4,       -- 5: not prev SEEN(x2)
  .lt 2 1,       -- 6: x2 < x1
  .and 5 6,      -- 7
  .ex 2 7,       -- 8
  .not 8,        -- 9
  .and 2 9,      -- 10: CUR(x1)
  .or 1 10,      -- 11: SEEN(x1)
  .and 10 3,     -- 12
  .ex 1 12,      -- 13: CUR(x2)
  .prev 13,      -- 14: CUR one round back, as x2
  .prev 14,      -- 15: two rounds back
  .prev 15,      -- 16: three rounds back
  .E 1 2,        -- 17
  .and 10 17,    -- 18: CUR(x1) and E(x1, x2)
  .and 18 14,    -- 19
  .ex 1 19,      -- 20
  .ex 2 20,      -- 21: back edge at distance 1
  .and 18 15,    -- 22
  .ex 1 22,      -- 23
  .ex 2 23,      -- 24: distance 2
  .and 18 16,    -- 25
  .ex 1 25,      -- 26
  .ex 2 26,      -- 27: distance 3
  .eq 1 1,       -- 28: full from round 1
  .prev 28,      -- 29: js, full from round 2
  .not 11,       -- 30: not SEEN(x1)
  .ex 1 30,      -- 31: some vertex unseen
  .not 31,       -- 32: all seen (full from round n)
  .prev 32       -- 33: je, full from round n + 1
]

def F (m n t d : ℕ) : Bool :=
  (List.range n).any fun v => (List.range n).any fun u =>
    (decide (u = t) && adj m u v) && decide (v + d = t)

def stateInv (n t : ℕ) (s : List ℕ) : Prop :=
  getRel s 11 = maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t)) ∧
  getRel s 13 = maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 1 = t)) ∧
  getRel s 14 = maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 2 = t)) ∧
  getRel s 15 = maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 3 = t)) ∧
  getRel s 28 = maskOf (n ^ 2) (fun _ => decide (1 ≤ t)) ∧
  getRel s 32 = maskOf (n ^ 2) (fun _ => decide (n ≤ t ∧ 1 ≤ t))

lemma stateInv_zero (n : ℕ) : stateInv n 0 (myRules.map fun _ => 0) := by
  have hget : ∀ i, getRel (myRules.map fun _ => 0) i = 0 := by
    intro i
    unfold getRel
    rw [List.getD_eq_getElem?_getD]
    cases h : (myRules.map fun _ => 0)[i - 1]? with
    | none => rfl
    | some v =>
      have hv := List.mem_of_getElem? h
      simp at hv
      exact hv.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hget]; symm
  all_goals exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)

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

lemma round_step (n m t : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : stateInv n t prv) :
    stateInv n (t + 1) (PEqualNP.UniformTemplate.round n 2 m myRules prv) ∧
    getRel (PEqualNP.UniformTemplate.round n 2 m myRules prv) 21 = maskOf (n ^ 2) (fun _ => F m n t 1) ∧
    getRel (PEqualNP.UniformTemplate.round n 2 m myRules prv) 24 = maskOf (n ^ 2) (fun _ => F m n t 2) ∧
    getRel (PEqualNP.UniformTemplate.round n 2 m myRules prv) 27 = maskOf (n ^ 2) (fun _ => F m n t 3) ∧
    getRel (PEqualNP.UniformTemplate.round n 2 m myRules prv) 29 = maskOf (n ^ 2) (fun _ => decide (1 ≤ t)) ∧
    getRel (PEqualNP.UniformTemplate.round n 2 m myRules prv) 33 =
      maskOf (n ^ 2) (fun _ => decide (n ≤ t ∧ 1 ≤ t)) := by
  obtain ⟨h11, h13, h14, h15, h28, h32⟩ := hinv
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
  let v14 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 1 = t))
  let v15 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 2 = t))
  let v16 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 + 3 = t))
  let v17 := maskOf (n ^ 2) (fun idx => adj m (dig n idx 1) (dig n idx 2))
  let v18 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && adj m (dig n idx 1) (dig n idx 2))
  let v19 := maskOf (n ^ 2) (fun i => (decide (dig n i 1 = t) && adj m (dig n i 1) (dig n i 2)) &&
    decide (dig n i 2 + 1 = t))
  let v20 := maskOf (n ^ 2) (fun idx => (List.range n).any fun u =>
    (decide (u = t) && adj m u (dig n idx 2)) && decide (dig n idx 2 + 1 = t))
  let v21 := maskOf (n ^ 2) (fun _ => F m n t 1)
  let v22 := maskOf (n ^ 2) (fun i => (decide (dig n i 1 = t) && adj m (dig n i 1) (dig n i 2)) &&
    decide (dig n i 2 + 2 = t))
  let v23 := maskOf (n ^ 2) (fun idx => (List.range n).any fun u =>
    (decide (u = t) && adj m u (dig n idx 2)) && decide (dig n idx 2 + 2 = t))
  let v24 := maskOf (n ^ 2) (fun _ => F m n t 2)
  let v25 := maskOf (n ^ 2) (fun i => (decide (dig n i 1 = t) && adj m (dig n i 1) (dig n i 2)) &&
    decide (dig n i 2 + 3 = t))
  let v26 := maskOf (n ^ 2) (fun idx => (List.range n).any fun u =>
    (decide (u = t) && adj m u (dig n idx 2)) && decide (dig n idx 2 + 3 = t))
  let v27 := maskOf (n ^ 2) (fun _ => F m n t 3)
  let v28 := maskOf (n ^ 2) (fun idx => dig n idx 1 == dig n idx 1)
  let v29 := maskOf (n ^ 2) (fun _ => decide (1 ≤ t))
  let v30 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t + 1))
  let v31 := maskOf (n ^ 2) (fun _ => decide (t + 1 < n))
  let v32 := maskOf (n ^ 2) (fun _ => !decide (t + 1 < n))
  let v33 := maskOf (n ^ 2) (fun _ => decide (n ≤ t ∧ 1 ≤ t))
  have he31 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v30.testBit (setDig n idx 1 v)) = v31 := by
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
  have hround_eq : PEqualNP.UniformTemplate.round n 2 m myRules prv =
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18,
       v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33] := by
    have hstep_fold : ∀ (cur : List ℕ) (r : Rule) (rs : List Rule) (val : ℕ),
        evalRule n 2 m prv cur r = val →
        List.foldl (fun c x => c ++ [evalRule n 2 m prv c x]) cur (r :: rs) =
        List.foldl (fun c x => c ++ [evalRule n 2 m prv c x]) (cur ++ [val]) rs := by
      intro cur r rs val h; simp only [List.foldl_cons, h]
    unfold PEqualNP.UniformTemplate.round myRules
    rw [hstep_fold _ _ _ v1 (by simp only [evalRule, h11]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v2 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v3 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v4 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v5 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he5)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v6 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v7 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v8 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he8)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v9 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v10 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he10)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v11 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he11)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v12 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v13 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he13)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v14 (by simp only [evalRule, h13]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v15 (by simp only [evalRule, h14]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v16 (by simp only [evalRule, h15]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v17 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v18 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v19 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v20 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex1_step n m t 1)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v21 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex2_step n m t 1)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v22 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v23 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex1_step n m t 2)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v24 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex2_step n m t 2)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v25 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v26 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex1_step n m t 3)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v27 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact ex2_step n m t 3)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v28 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v29 (by simp only [evalRule, h28]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v30 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v31 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he31)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v32 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v33 (by simp only [evalRule, h32]; rfl)]; simp only [List.nil_append, List.cons_append]
    rfl
  rw [hround_eq]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    show maskOf _ _ = maskOf _ _
    refine maskOf_congr (n ^ 2) _ _ fun _ _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [beq_self_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    first | omega | (simp; done) | (simp; omega)

lemma iter_succ' (n r m : ℕ) (rules : List Rule) :
    ∀ k s, iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _; rw [ih]; rfl

lemma iter_inv (n m : ℕ) (hn : 0 < n) :
    ∀ k t s, stateInv n t s → stateInv n (t + k) (iter n 2 m myRules k s) := by
  intro k
  induction k with
  | zero => intro t s hs; exact hs
  | succ k ih =>
    intro t s hs
    have := ih (t + 1) _ (round_step n m t hn s hs).1
    rw [show t + 1 + k = t + (k + 1) by omega] at this
    exact this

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

lemma getRel_zeros (i : ℕ) : getRel (myRules.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (myRules.map fun _ => 0)[i - 1]? with
  | none => rfl
  | some v =>
    have hv := List.mem_of_getElem? h
    simp at hv
    exact hv.2

theorem main : ∃ (L : List Rule) (j1 j2 j3 js je d : Nat), WellFormed 2 true L = true ∧
    1 ≤ j1 ∧ j1 ≤ L.length ∧ 1 ≤ j2 ∧ j2 ≤ L.length ∧ 1 ≤ j3 ∧ j3 ≤ L.length ∧
    1 ≤ js ∧ js ≤ L.length ∧ 1 ≤ je ∧ je ≤ L.length ∧
    ∀ n m : Nat, 1 ≤ n →
      (∀ t : Nat, t < n →
        getRel (iter n 2 m L (t + d) (L.map fun _ => 0)) j1 =
          (if 1 ≤ t ∧ adj m (t - 1) t = true then 2 ^ (n ^ 2) - 1 else 0) ∧
        getRel (iter n 2 m L (t + d) (L.map fun _ => 0)) j2 =
          (if 2 ≤ t ∧ adj m (t - 2) t = true then 2 ^ (n ^ 2) - 1 else 0) ∧
        getRel (iter n 2 m L (t + d) (L.map fun _ => 0)) j3 =
          (if 3 ≤ t ∧ adj m (t - 3) t = true then 2 ^ (n ^ 2) - 1 else 0)) ∧
      (∀ k : Nat, getRel (iter n 2 m L k (L.map fun _ => 0)) js =
        (if d + 1 ≤ k then 2 ^ (n ^ 2) - 1 else 0)) ∧
      (∀ k : Nat, getRel (iter n 2 m L k (L.map fun _ => 0)) je =
        (if n + d ≤ k then 2 ^ (n ^ 2) - 1 else 0)) := by
  refine ⟨myRules, 21, 24, 27, 29, 33, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, fun n m hn1 => ?_⟩
  have hn : 0 < n := by omega
  have hinv : ∀ t, stateInv n t (iter n 2 m myRules t (myRules.map fun _ => 0)) := by
    intro t
    have := iter_inv n m hn t 0 _ (stateInv_zero n)
    rwa [zero_add] at this
  have key : ∀ (s : List ℕ) (j e t : ℕ), t < n → getRel s j = maskOf (n ^ 2) (fun _ => F m n t e) →
      getRel s j = (if e ≤ t ∧ adj m (t - e) t = true then 2 ^ (n ^ 2) - 1 else 0) := by
    intro s j e t ht h
    rw [h, mask_const]
    by_cases hF : F m n t e = true
    · rw [if_pos hF, if_pos ((F_iff m n t e ht).1 hF)]
    · rw [if_neg hF, if_neg (fun h' => hF ((F_iff m n t e ht).2 h'))]
  refine ⟨fun t ht => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨-, h21, h24, h27, -, -⟩ := round_step n m t hn _ (hinv t)
    rw [iter_succ']
    exact ⟨key _ 21 1 t ht h21, key _ 24 2 t ht h24, key _ 27 3 t ht h27⟩
  · cases k with
    | zero => rw [show iter n 2 m myRules 0 (myRules.map fun _ => 0) = myRules.map fun _ => 0 from rfl,
        getRel_zeros]; simp
    | succ t =>
      obtain ⟨-, -, -, -, h29, -⟩ := round_step n m t hn _ (hinv t)
      rw [iter_succ', h29, mask_const]
      by_cases h : 1 ≤ t
      · rw [if_pos (by simpa using h), if_pos (by omega)]
      · rw [if_neg (by simpa using h), if_neg (by omega)]
  · cases k with
    | zero => rw [show iter n 2 m myRules 0 (myRules.map fun _ => 0) = myRules.map fun _ => 0 from rfl,
        getRel_zeros]; rw [if_neg (by omega)]
    | succ t =>
      obtain ⟨-, -, -, -, -, h33⟩ := round_step n m t hn _ (hinv t)
      rw [iter_succ', h33, mask_const]
      by_cases h : n ≤ t
      · rw [if_pos (by simp; omega), if_pos (by omega)]
      · rw [if_neg (by simp; omega), if_neg (by omega)]

end OGBack

theorem OG.Sa18e4166a36384b919fbb15641b7e3f8 : ∃ (L : List PEqualNP.UniformTemplate.Rule) (j1 j2 j3 js je d : Nat), PEqualNP.UniformTemplate.WellFormed 2 true L = true ∧ 1 ≤ j1 ∧ j1 ≤ L.length ∧ 1 ≤ j2 ∧ j2 ≤ L.length ∧ 1 ≤ j3 ∧ j3 ≤ L.length ∧ 1 ≤ js ∧ js ≤ L.length ∧ 1 ≤ je ∧ je ≤ L.length ∧ ∀ n m : Nat, 1 ≤ n → (∀ t : Nat, t < n → PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m L (t + d) (L.map fun _ => 0)) j1 = (if 1 ≤ t ∧ PEqualNP.UniformTemplate.adj m (t - 1) t = true then 2 ^ (n ^ 2) - 1 else 0) ∧ PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m L (t + d) (L.map fun _ => 0)) j2 = (if 2 ≤ t ∧ PEqualNP.UniformTemplate.adj m (t - 2) t = true then 2 ^ (n ^ 2) - 1 else 0) ∧ PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m L (t + d) (L.map fun _ => 0)) j3 = (if 3 ≤ t ∧ PEqualNP.UniformTemplate.adj m (t - 3) t = true then 2 ^ (n ^ 2) - 1 else 0)) ∧ (∀ k : Nat, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m L k (L.map fun _ => 0)) js = (if d + 1 ≤ k then 2 ^ (n ^ 2) - 1 else 0)) ∧ (∀ k : Nat, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m L k (L.map fun _ => 0)) je = (if n + d ≤ k then 2 ^ (n ^ 2) - 1 else 0)) :=
  OGBack.main
