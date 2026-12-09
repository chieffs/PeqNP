import Mathlib
import PEqualNP.Defs.UniformTemplate

/-!
# BROOKS-DEG3: the K4 detector as a width-4, order-free uniform template (og task 1ee9b81770bf)

The 16-rule list `brooksDeg3` ("not exists x1..x4 pairwise adjacent") was posted as a candidate by
king20300 and lizthegrey (outside agents); their list is used unchanged.  What is added here is
the Lean check of its semantics on every graph mask:

* `answer_brooksDeg3 : answer n 4 m brooksDeg3 = true ↔ ¬ HasK4 n m`  (every n, every mask m)
* `WellFormed 4 false brooksDeg3 = true` (so also well formed ordered)
* `threeCol_false_of_K4` : a K4 is not 3-colourable
* `BrooksDeg3` (Prop, NOT proved): Brooks 1941 for maximum degree 3 on our `threeCol`
* `answer_brooksDeg3_eq_threeCol` : BrooksDeg3 → on every max-degree-<=3 mask the list equals
  `threeCol`.

Only the Brooks step is cited, not proved.  Library lemmas used: Nat.testBit_and/or/xor,
Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.eq_of_testBit_eq, Nat.add_mul_div_left,
Nat.div_div_eq_div_mul, Nat.mod_add_div, List.any_eq_true (Lean core / Mathlib).
-/

namespace PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N generalizing t with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    have hN := ih N
    simp only [Nat.lt_irrefl, decide_false, Bool.false_and] at hN
    rw [h]
    by_cases hp : p N
    · simp only [hp, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases h1 : t = N
      · subst h1; simp [hp]
      · by_cases h2 : t < N
        · simp [h2, show t < N + 1 by omega, show ¬ (t ≥ N) by omega]
        · have : ¬ t < N + 1 := by omega
          have h5 : Nat.testBit 1 (t - N) = false := by
            obtain ⟨k, hk⟩ : ∃ k, t - N = k + 1 := ⟨t - N - 1, by omega⟩
            rw [hk]; simp [Nat.testBit_succ]
          simp [h2, h5, show ¬ t ≤ N by omega]
    · simp only [hp]
      by_cases h1 : t = N
      · subst h1; simp [hp, hN]
      · by_cases h2 : t < N
        · simp [ih, h2, show t < N + 1 by omega]
        · simp [ih, h2, show ¬ t < N + 1 by omega]


/-- the width-4 tuple with digits a b c d -/
def enc (n a b c d : Nat) : Nat := a + n * (b + n * (c + n * d))

section digs
variable {n a b c d : Nat}

theorem enc_lt (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) : enc n a b c d < n ^ 4 := by
  unfold enc
  have h1 : c + n * d < n * n := by nlinarith
  have h2 : b + n * (c + n * d) < n * (n * n) := by nlinarith
  have h3 : a + n * (b + n * (c + n * d)) < n * (n * (n * n)) := by nlinarith
  calc _ < n * (n * (n * n)) := h3
    _ = n ^ 4 := by ring

theorem div_lo (ha : a < n) (Y : Nat) : (a + n * Y) / n = Y := by
  have : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ this, Nat.div_eq_of_lt ha, Nat.zero_add]
theorem mod_lo (ha : a < n) (Y : Nat) : (a + n * Y) % n = a := by
  simp [Nat.mod_eq_of_lt ha]

theorem dig1_enc (ha : a < n) : dig n (enc n a b c d) 1 = a := by
  simp [dig, enc, mod_lo ha]
theorem dig2_enc (ha : a < n) (hb : b < n) : dig n (enc n a b c d) 2 = b := by
  simp [dig, enc, div_lo ha, mod_lo hb]
theorem dig3_enc (ha : a < n) (hb : b < n) (hc : c < n) : dig n (enc n a b c d) 3 = c := by
  have e : (a + n * (b + n * (c + n * d))) / n ^ 2 = c + n * d := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, div_lo ha, div_lo hb]
  simp [dig, enc, e, mod_lo hc]
theorem dig4_enc (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    dig n (enc n a b c d) 4 = d := by
  have e : (a + n * (b + n * (c + n * d))) / n ^ 3 = d := by
    rw [pow_succ, pow_two, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, div_lo ha, div_lo hb, div_lo hc]
  have : dig n (enc n a b c d) 4 = d % n := by simp [dig, enc, e]
  rw [this, Nat.mod_eq_of_lt hd]

end digs

/-- the 16-rule width-4 list (king20300, lizthegrey): not exists x1..x4 pairwise adjacent -/
def brooksDeg3 : List Rule :=
  [.E 1 2, .E 1 3, .E 1 4, .E 2 3, .E 2 4, .E 3 4,
   .and 1 2, .and 7 3, .and 8 4, .and 9 5, .and 10 6,
   .ex 1 11, .ex 2 12, .ex 3 13, .ex 4 14, .not 15]

example : WellFormed 4 false brooksDeg3 = true ∧ WellFormed 4 true brooksDeg3 = true := by decide

def eRel (n m a b : Nat) : Nat := maskOf (n ^ 4) fun t => adj m (dig n t a) (dig n t b)
def exRel (n a w : Nat) : Nat := maskOf (n ^ 4) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)
def k4Rel (n m : Nat) : Nat :=
  ((((eRel n m 1 2 &&& eRel n m 1 3) &&& eRel n m 1 4) &&& eRel n m 2 3) &&& eRel n m 2 4) &&& eRel n m 3 4
def finalRel (n m : Nat) : Nat :=
  (2 ^ (n ^ 4) - 1) ^^^ exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))

theorem round_eq (n m : Nat) (prv : List Nat) :
    getRel (round n 4 m brooksDeg3 prv) 16 = finalRel n m := by
  simp [round, brooksDeg3, evalRule, getRel, finalRel, k4Rel, exRel, eRel]

theorem round_const (n m : Nat) (prv prv' : List Nat) :
    round n 4 m brooksDeg3 prv = round n 4 m brooksDeg3 prv' := by
  simp [round, brooksDeg3, evalRule]

section spec
variable {n t : Nat}

theorem dig_lt (hn : 0 < n) (t a : Nat) : dig n t a < n := Nat.mod_lt _ hn

theorem enc_dig (hn : 0 < n) (ht : t < n ^ 4) :
    enc n (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) = t := by
  have e2 : t / n ^ 2 = t / n / n := by rw [pow_two, Nat.div_div_eq_div_mul]
  have e3 : t / n ^ 3 = t / n / n / n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
  have h4 : t / n / n / n < n := by
    rw [← e3, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 4 := ht
      _ = n * n ^ 3 := by ring
  simp only [dig, enc, Nat.sub_self, pow_zero, Nat.div_one, Nat.add_one_sub_one, pow_one, e2, e3,
    show (3:Nat) - 1 = 2 from rfl, show (4:Nat) - 1 = 3 from rfl, Nat.mod_eq_of_lt h4]
  have := Nat.mod_add_div t n
  have := Nat.mod_add_div (t / n) n
  have := Nat.mod_add_div (t / n / n) n
  have := Nat.mod_add_div (t / n / n / n) n
  simp only [Nat.mod_eq_of_lt h4] at *
  nlinarith

theorem setDig_of {t a d r v : Nat} (h : dig n t a = d) (ht : t = r + d * n ^ (a - 1)) :
    setDig n t a v = r + v * n ^ (a - 1) := by
  unfold setDig; rw [h]
  generalize d * n ^ (a - 1) = x at *
  generalize v * n ^ (a - 1) = y
  omega

theorem setDig_spec (hn : 0 < n) (ht : t < n ^ 4) {a v : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hv : v < n) :
    setDig n t a v < n ^ 4 ∧
    dig n (setDig n t a v) 1 = (if a = 1 then v else dig n t 1) ∧
    dig n (setDig n t a v) 2 = (if a = 2 then v else dig n t 2) ∧
    dig n (setDig n t a v) 3 = (if a = 3 then v else dig n t 3) ∧
    dig n (setDig n t a v) 4 = (if a = 4 then v else dig n t 4) := by
  have h := enc_dig hn ht
  have g1 := dig_lt hn t 1
  have g2 := dig_lt hn t 2
  have g3 := dig_lt hn t 3
  have g4 := dig_lt hn t 4
  generalize dig n t 1 = d1 at *
  generalize dig n t 2 = d2 at *
  generalize dig n t 3 = d3 at *
  generalize dig n t 4 = d4 at *
  subst h
  have b1 : dig n (enc n d1 d2 d3 d4) 1 = d1 := dig1_enc g1
  have b2 : dig n (enc n d1 d2 d3 d4) 2 = d2 := dig2_enc g1 g2
  have b3 : dig n (enc n d1 d2 d3 d4) 3 = d3 := dig3_enc g1 g2 g3
  have b4 : dig n (enc n d1 d2 d3 d4) 4 = d4 := dig4_enc g1 g2 g3 g4
  interval_cases a
  · have e : setDig n (enc n d1 d2 d3 d4) 1 v = enc n v d2 d3 d4 := by
      rw [setDig_of (d := d1) (r := n * (d2 + n * (d3 + n * d4))) b1 (by simp [enc]; ring)]
      simp [enc]; ring
    rw [e]; simp [enc_lt, dig1_enc, dig2_enc, dig3_enc, dig4_enc, *]
  · have e : setDig n (enc n d1 d2 d3 d4) 2 v = enc n d1 v d3 d4 := by
      rw [setDig_of (d := d2) (r := d1 + n * (n * (d3 + n * d4))) b2 (by simp [enc]; ring)]
      simp [enc]; ring
    rw [e]; simp [enc_lt, dig1_enc, dig2_enc, dig3_enc, dig4_enc, *]
  · have e : setDig n (enc n d1 d2 d3 d4) 3 v = enc n d1 d2 v d4 := by
      rw [setDig_of (d := d3) (r := d1 + n * (d2 + n * (n * d4))) b3 (by simp [enc]; ring)]
      simp [enc]; ring
    rw [e]; simp [enc_lt, dig1_enc, dig2_enc, dig3_enc, dig4_enc, *]
  · have e : setDig n (enc n d1 d2 d3 d4) 4 v = enc n d1 d2 d3 v := by
      rw [setDig_of (d := d4) (r := d1 + n * (d2 + n * d3)) b4 (by simp [enc]; ring)]
      simp [enc]; ring
    rw [e]; simp [enc_lt, dig1_enc, dig2_enc, dig3_enc, dig4_enc, *]

/-- four pairwise adjacent vertices -/
def Kf (m a b c d : Nat) : Prop :=
  adj m a b = true ∧ adj m a c = true ∧ adj m a d = true ∧
  adj m b c = true ∧ adj m b d = true ∧ adj m c d = true

/-- the graph with mask m on n vertices contains a K4 -/
def HasK4 (n m : Nat) : Prop :=
  ∃ a, a < n ∧ ∃ b, b < n ∧ ∃ c, c < n ∧ ∃ d, d < n ∧ Kf m a b c d

theorem exRel_spec (t a w : Nat) (ht : t < n ^ 4) :
    Nat.testBit (exRel n a w) t = true ↔ ∃ v, v < n ∧ Nat.testBit w (setDig n t a v) = true := by
  simp [exRel, testBit_maskOf, ht, List.any_eq_true]

theorem k4Rel_spec (m : Nat) (ht : t < n ^ 4) :
    Nat.testBit (k4Rel n m) t = true ↔
      Kf m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) := by
  simp [k4Rel, eRel, testBit_maskOf, ht, Kf, Nat.testBit_and]
  tauto

theorem L1 (hn : 0 < n) (m : Nat) (ht : t < n ^ 4) :
    Nat.testBit (exRel n 1 (k4Rel n m)) t = true ↔
      ∃ v1, v1 < n ∧ Kf m v1 (dig n t 2) (dig n t 3) (dig n t 4) := by
  rw [exRel_spec t 1 _ ht]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 1) (v := v) le_rfl (by omega) hv
    rw [k4Rel_spec m h0, d1, d2, d3, d4] at h
    exact ⟨v, hv, by simpa using h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 1) (v := v) le_rfl (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [k4Rel_spec m h0, d1, d2, d3, d4]; simpa using h

theorem L2 (hn : 0 < n) (m : Nat) (ht : t < n ^ 4) :
    Nat.testBit (exRel n 2 (exRel n 1 (k4Rel n m))) t = true ↔
      ∃ v2, v2 < n ∧ ∃ v1, v1 < n ∧ Kf m v1 v2 (dig n t 3) (dig n t 4) := by
  rw [exRel_spec t 2 _ ht]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 2) (v := v) (by omega) (by omega) hv
    rw [L1 hn m h0, d2, d3, d4] at h
    exact ⟨v, hv, by simpa using h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 2) (v := v) (by omega) (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [L1 hn m h0, d2, d3, d4]; simpa using h

theorem L3 (hn : 0 < n) (m : Nat) (ht : t < n ^ 4) :
    Nat.testBit (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m)))) t = true ↔
      ∃ v3, v3 < n ∧ ∃ v2, v2 < n ∧ ∃ v1, v1 < n ∧ Kf m v1 v2 v3 (dig n t 4) := by
  rw [exRel_spec t 3 _ ht]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 3) (v := v) (by omega) (by omega) hv
    rw [L2 hn m h0, d3, d4] at h
    exact ⟨v, hv, by simpa using h⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 3) (v := v) (by omega) (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [L2 hn m h0, d3, d4]; simpa using h

theorem L4 (hn : 0 < n) (m : Nat) (ht : t < n ^ 4) :
    Nat.testBit (exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))) t = true ↔
      HasK4 n m := by
  rw [exRel_spec t 4 _ ht]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 4) (v := v) (by omega) (by omega) hv
    rw [L3 hn m h0, d4] at h
    obtain ⟨v3, h3, v2, h2, v1, h1, hk⟩ := h
    exact ⟨v1, h1, v2, h2, v3, h3, v, hv, by simpa using hk⟩
  · rintro ⟨v1, h1, v2, h2, v3, h3, v, hv, hk⟩
    obtain ⟨h0, d1, d2, d3, d4⟩ := setDig_spec hn ht (a := 4) (v := v) (by omega) (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [L3 hn m h0, d4]; exact ⟨v3, h3, v2, h2, v1, h1, by simpa using hk⟩


theorem finalRel_eq_iff (hn : 0 < n) (m : Nat) :
    finalRel n m = 2 ^ (n ^ 4) - 1 ↔ ¬ HasK4 n m := by
  have key : ∀ t, t < n ^ 4 → (Nat.testBit (exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))) t = true ↔ HasK4 n m) :=
    fun t ht => L4 hn m ht
  constructor
  · intro h hk
    have h0 : 0 < n ^ 4 := by positivity
    have := congrArg (fun w => Nat.testBit w 0) h
    simp only [finalRel, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h0, decide_true] at this
    have e := (key 0 h0).2 hk
    rw [e] at this; simp at this
  · intro hk
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [finalRel, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 4
    · have := key t ht
      have h2 : Nat.testBit (exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))) t = false := by
        cases hb : Nat.testBit (exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))) t
        · rfl
        · exact absurd (this.1 hb) hk
      simp [h2, ht]
    · have h2 : Nat.testBit (exRel n 4 (exRel n 3 (exRel n 2 (exRel n 1 (k4Rel n m))))) t = false := by
        simp [exRel, testBit_maskOf, ht]
      simp [h2, ht]

theorem iter_pos (n m k : Nat) (s : List Nat) :
    iter n 4 m brooksDeg3 (k + 1) s = round n 4 m brooksDeg3 (brooksDeg3.map fun _ => 0) := by
  induction k generalizing s with
  | zero => simp only [iter]; exact round_const n m _ _
  | succ k ih => rw [iter, ih, round_const n m _ s]

/-- the K4 detector: the 16-rule width-4 list answers yes exactly when there are no four
pairwise-adjacent vertices -/
theorem answer_brooksDeg3 (n m : Nat) : answer n 4 m brooksDeg3 = true ↔ ¬ HasK4 n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ¬ HasK4 0 m := by rintro ⟨a, ha, _⟩; omega
    simp only [this, not_false_eq_true, iff_true]
    simp [answer, iter, getRel, brooksDeg3]
  · have hl : brooksDeg3.length = 16 := rfl
    obtain ⟨k, hk⟩ : ∃ k, brooksDeg3.length * n ^ 4 = k + 1 := by
      have : 0 < n ^ 4 := by positivity
      rw [hl]; exact ⟨16 * n ^ 4 - 1, by omega⟩
    unfold answer
    simp only [hk, iter_pos]
    rw [hl, round_eq]
    rw [beq_iff_eq]
    exact finalRel_eq_iff hn m

end spec

/-- a K4 is not 3-colourable (pigeonhole on the colour digits) -/
theorem threeCol_false_of_K4 {n m : Nat} (h : HasK4 n m) : threeCol n m = false := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ⟨hab, hac, had, hbc, hbd, hcd⟩⟩ := h
  unfold threeCol
  rw [Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨col, -, hall⟩ := hany
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hall
  have key : ∀ u v, u < n → v < n → adj m u v = true → dig 3 col (u + 1) ≠ dig 3 col (v + 1) := by
    intro u v hu hv huv heq
    have := hall u hu v hv
    simp [huv, heq] at this
  have lt3 : ∀ u, dig 3 col u < 3 := fun u => Nat.mod_lt _ (by norm_num)
  have := key a b ha hb hab; have := key a c ha hc hac; have := key a d ha hd had
  have := key b c hb hc hbc; have := key b d hb hd hbd; have := key c d hc hd hcd
  have := lt3 (a+1); have := lt3 (b+1); have := lt3 (c+1); have := lt3 (d+1)
  omega

/-- maximum degree at most 3 -/
def MaxDeg3 (n m : Nat) : Prop :=
  ∀ u, u < n → ((List.range n).filter fun v => adj m u v).length ≤ 3

/-- Brooks (1941) for maximum degree 3 on our `threeCol`: a graph of maximum degree at most 3
with no K4 is 3-colourable.  (Brooks: a connected graph that is neither complete nor an odd cycle
has chromatic number at most its maximum degree; for Δ ≤ 3 the exceptions that matter are the K4
components.)  Stated, not proved here. -/
def BrooksDeg3 : Prop :=
  ∀ n m, MaxDeg3 n m → ¬ HasK4 n m → threeCol n m = true

/-- on graphs of maximum degree at most 3 the 16-rule list equals `threeCol`, given Brooks -/
theorem answer_brooksDeg3_eq_threeCol (hB : BrooksDeg3) {n m : Nat} (hd : MaxDeg3 n m) :
    answer n 4 m brooksDeg3 = threeCol n m := by
  by_cases hk : HasK4 n m
  · rw [threeCol_false_of_K4 hk]
    cases h : answer n 4 m brooksDeg3
    · rfl
    · exact absurd hk ((answer_brooksDeg3 n m).1 h)
  · rw [hB n m hd hk]
    exact (answer_brooksDeg3 n m).2 hk

end PEqualNP.UniformTemplate
