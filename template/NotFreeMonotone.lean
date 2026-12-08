import Mathlib
import PEqualNP.Defs.UniformTemplate

namespace OGMono

open PEqualNP.UniformTemplate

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

/-! A rule list with no NOT rule is monotone in the edge mask: every relation only gains tuples
when edges are added. Its answer on the empty graph on 4 vertices therefore carries over to K4,
while threeCol separates them, so no such list decides three-colourability. -/

def Sub (a b : ℕ) : Prop := ∀ t, a.testBit t = true → b.testBit t = true
def Bnd (N a : ℕ) : Prop := ∀ t, N ≤ t → a.testBit t = false
def LSub (l l' : List ℕ) : Prop := ∀ i, Sub (getRel l i) (getRel l' i)
def LBnd (N : ℕ) (l : List ℕ) : Prop := ∀ i, Bnd N (getRel l i)

lemma sub_maskOf (N : ℕ) (p q : ℕ → Bool) (h : ∀ t, t < N → p t = true → q t = true) :
    Sub (maskOf N p) (maskOf N q) := by
  intro t ht
  rw [testBit_maskOf] at ht ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, h t ht.1 ht.2⟩

lemma bnd_maskOf (N : ℕ) (p : ℕ → Bool) : Bnd N (maskOf N p) := by
  intro t ht
  rw [testBit_maskOf]
  simp [show ¬ t < N by omega]

lemma adj_mono {m m' : ℕ} (hm : Sub m m') (u v : ℕ) : adj m u v = true → adj m' u v = true := by
  unfold adj
  simp only [Bool.and_eq_true]
  exact fun ⟨h1, h2⟩ => ⟨h1, hm _ h2⟩

lemma getRel_snoc (l : List ℕ) (x i : ℕ) :
    getRel (l ++ [x]) i = if i - 1 < l.length then getRel l i else if i - 1 = l.length then x else 0 := by
  unfold getRel
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · rw [List.getD_append_right _ _ _ _ (by omega), h2, Nat.sub_self]; rfl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_default]
    simp; omega

lemma lsub_snoc {l l' : List ℕ} {x x' : ℕ} (hl : l.length = l'.length) (h : LSub l l') (hx : Sub x x') :
    LSub (l ++ [x]) (l' ++ [x']) := by
  intro i
  rw [getRel_snoc, getRel_snoc, ← hl]
  split_ifs
  · exact h i
  · exact hx
  · exact fun _ h => h

lemma lbnd_snoc {N : ℕ} {l : List ℕ} {x : ℕ} (h : LBnd N l) (hx : Bnd N x) : LBnd N (l ++ [x]) := by
  intro i
  rw [getRel_snoc]
  split_ifs
  · exact h i
  · exact hx
  · intro t _; simp

lemma eval_mono (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {prv prv' cur cur' : List ℕ}
    (hp : LSub prv prv') (hc : LSub cur cur') (rl : Rule) (hrl : ∀ i, rl ≠ .not i) :
    Sub (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
  cases rl with
  | E a b => exact sub_maskOf _ _ _ fun t _ h => adj_mono hm _ _ h
  | eq a b => exact fun t h => h
  | lt a b => exact fun t h => h
  | and i k =>
    intro t h
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at h ⊢
    exact ⟨hc i t h.1, hc k t h.2⟩
  | or i k =>
    intro t h
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hc i t h)
    · exact Or.inr (hc k t h)
  | ex a i =>
    refine sub_maskOf _ _ _ fun t _ h => ?_
    simp only [List.any_eq_true] at h ⊢
    obtain ⟨v, hv, h⟩ := h
    exact ⟨v, hv, hc i _ h⟩
  | not i => exact absurd rfl (hrl i)
  | prev i => exact hp i

lemma eval_bnd (n r m : ℕ) {prv cur : List ℕ} (hp : LBnd (n ^ r) prv) (hc : LBnd (n ^ r) cur)
    (rl : Rule) : Bnd (n ^ r) (evalRule n r m prv cur rl) := by
  cases rl with
  | E a b => exact bnd_maskOf _ _
  | eq a b => exact bnd_maskOf _ _
  | lt a b => exact bnd_maskOf _ _
  | and i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_and, hc i t ht, Bool.false_and]
  | or i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_or, hc i t ht, hc k t ht, Bool.or_false]
  | ex a i => exact bnd_maskOf _ _
  | not i =>
    intro t ht
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hc i t ht]
    simp; omega
  | prev i => exact hp i

lemma fold_mono (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {prv prv' : List ℕ} (hp : LSub prv prv')
    (hpb : LBnd (n ^ r) prv') :
    ∀ (rules : List Rule), (∀ rl ∈ rules, ∀ i, rl ≠ .not i) → ∀ cur cur' : List ℕ,
      cur.length = cur'.length → LSub cur cur' → LBnd (n ^ r) cur' →
      let f := fun c rl => c ++ [evalRule n r m prv c rl]
      let f' := fun c rl => c ++ [evalRule n r m' prv' c rl]
      (rules.foldl f cur).length = (rules.foldl f' cur').length ∧
      LSub (rules.foldl f cur) (rules.foldl f' cur') ∧ LBnd (n ^ r) (rules.foldl f' cur') := by
  intro rules
  induction rules with
  | nil => intro _ cur cur' hl hs hb; exact ⟨hl, hs, hb⟩
  | cons rl rest ih =>
    intro hr cur cur' hl hs hb
    simp only [List.foldl_cons]
    exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) _ _ (by simp [hl])
      (lsub_snoc hl hs (eval_mono n r hm hp hs rl (hr rl List.mem_cons_self)))
      (lbnd_snoc hb (eval_bnd n r m' hpb hb rl))

lemma iter_mono (n r : ℕ) {m m' : ℕ} (hm : Sub m m') (rules : List Rule)
    (hr : ∀ rl ∈ rules, ∀ i, rl ≠ .not i) :
    ∀ k s s', LSub s s' → LBnd (n ^ r) s' →
      LSub (iter n r m rules k s) (iter n r m' rules k s') ∧ LBnd (n ^ r) (iter n r m' rules k s') := by
  intro k
  induction k with
  | zero => intro s s' h hb; exact ⟨h, hb⟩
  | succ k ih =>
    intro s s' h hb
    obtain ⟨-, h1, h2⟩ := fold_mono n r hm h hb rules hr [] [] rfl (fun i _ h => h)
      (fun i t _ => by simp [getRel])
    exact ih _ _ h1 h2

lemma lsub_zeros (rules : List Rule) : LSub (rules.map fun _ => 0) (rules.map fun _ => 0) :=
  fun _ _ h => h

lemma getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (l.map fun _ => 0)[i - 1]? with
  | none => rfl
  | some v =>
    have hv := List.mem_of_getElem? h
    simp at hv
    exact hv.2

lemma answer_mono (n r : ℕ) {m m' : ℕ} (hm : Sub m m') (rules : List Rule)
    (hr : ∀ rl ∈ rules, ∀ i, rl ≠ .not i) (h : answer n r m rules = true) : answer n r m' rules = true := by
  unfold answer at h ⊢
  simp only [beq_iff_eq] at h ⊢
  obtain ⟨h1, h2⟩ := iter_mono n r hm rules hr (rules.length * n ^ r) _ _ (lsub_zeros rules)
    (fun i t _ => by rw [getRel_zeros]; simp)
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n ^ r
  · have := h1 rules.length t (by rw [h, Nat.testBit_two_pow_sub_one]; simpa using ht)
    rw [this, Nat.testBit_two_pow_sub_one]; simpa using ht
  · rw [h2 rules.length t (by omega), Nat.testBit_two_pow_sub_one]; simpa using ht

theorem threeCol_empty4 : threeCol 4 0 = true := by decide
theorem threeCol_K4 : threeCol 4 63 = false := by decide

theorem main : ∀ (r : ℕ) (R : List Rule), (∀ i : ℕ, Rule.not i ∉ R) →
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, answer n r m R = threeCol n m) := by
  intro r R hnot h
  have hr : ∀ rl ∈ R, ∀ i, rl ≠ .not i := fun rl hrl i he => hnot i (he ▸ hrl)
  have h1 := h 4 (by norm_num) 0
  have h2 := h 4 (by norm_num) 63
  rw [threeCol_empty4] at h1
  rw [threeCol_K4] at h2
  have := answer_mono 4 r (m := 0) (m' := 63) (fun t ht => by simp at ht) R hr h1
  rw [h2] at this
  exact Bool.false_ne_true this

end OGMono
