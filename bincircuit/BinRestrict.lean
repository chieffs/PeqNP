import PEqualNP.Defs.BinaryCircuit
import Mathlib

/-!
# Restriction / gate-elimination library for `BinaryCircuit`

`wl gs x` is the wire list of the gates `gs` on input `x` (`BinaryCircuit.wires` unfolded).

The engine (`compress_eval`): give every wire `u` a *representation* `f u (wire (v u))`, i.e. the
value of wire `u` (on the inputs of interest) is a unary function of an earlier *kept* wire.
Keep only the gates marked `keep`; every kept gate absorbs the unary functions of the wires it
reads into its own two-input operation (every operation is allowed, so this is free), and may
additionally be stored negated (`pol`), so that a negated copy at the output costs nothing.
The new circuit has one gate per kept gate. One-gate drop, CONST-PROP and WIRE-PROP are instances.
-/

namespace PEqualNP.MetaComplexity.BinRestrict

open PEqualNP.MetaComplexity

/-- One evaluation step (the fold body of `BinaryCircuit.wires`). -/
def step (w : List Bool) (g : BinaryGate) : List Bool :=
  w ++ [g.op (w.getD g.left false) (w.getD g.right false)]

/-- The wires of a gate list on input `x`. -/
def wl (gs : List BinaryGate) (x : List Bool) : List Bool := gs.foldl step x

theorem wires_eq (C : BinaryCircuit) (x : List Bool) : C.wires x = wl C.gates x := rfl

theorem wl_append (gs hs : List BinaryGate) (x : List Bool) :
    wl (gs ++ hs) x = wl hs (wl gs x) := List.foldl_append

theorem wl_length (gs : List BinaryGate) (x : List Bool) :
    (wl gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wl]
  | cons g gs ih =>
    show (wl gs (step x g)).length = _
    rw [ih]; simp [step]; omega

theorem prefix_wl (gs : List BinaryGate) (x : List Bool) : x <+: wl gs x := by
  induction gs generalizing x with
  | nil => exact List.prefix_refl x
  | cons g gs ih =>
    exact (List.prefix_append x _).trans (ih (step x g))

theorem getD_of_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {a : ℕ} (ha : a < l₁.length) :
    l₂.getD a false = l₁.getD a false := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha]

/-- The value gate `j` reads at wire `a`: wires not yet produced read `false`. -/
def rd (gs : List BinaryGate) (x : List Bool) (j a : ℕ) : Bool :=
  if a < x.length + j then (wl gs x).getD a false else false

theorem rd_eq_take (gs : List BinaryGate) (x : List Bool) (j a : ℕ) (hj : j ≤ gs.length) :
    rd gs x j a = (wl (gs.take j) x).getD a false := by
  have hp : wl (gs.take j) x <+: wl gs x := by
    conv_rhs => rw [← List.take_append_drop j gs, wl_append]
    exact prefix_wl _ _
  have hl : (wl (gs.take j) x).length = x.length + j := by
    rw [wl_length, List.length_take, min_eq_left hj]
  unfold rd
  split_ifs with ha
  · exact getD_of_prefix hp (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem wl_gate (gs : List BinaryGate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wl gs x).getD (x.length + j) false =
      gs[j].op (rd gs x j gs[j].left) (rd gs x j gs[j].right) := by
  have hsplit : gs = gs.take j ++ (gs[j] :: gs.drop (j + 1)) := by
    simp
  have hp : step (wl (gs.take j) x) gs[j] <+: wl gs x := by
    conv_rhs => rw [hsplit, wl_append]
    exact prefix_wl _ _
  have hl : (wl (gs.take j) x).length = x.length + j := by
    rw [wl_length, List.length_take, min_eq_left hj.le]
  rw [getD_of_prefix hp (by simp [step, hl]), rd_eq_take _ _ _ _ hj.le,
    rd_eq_take _ _ _ _ hj.le]
  simp [step, List.getD_eq_getElem?_getD, hl]

theorem wl_input (gs : List BinaryGate) (x : List Bool) (a : ℕ) (ha : a < x.length) :
    (wl gs x).getD a false = x.getD a false :=
  getD_of_prefix (prefix_wl gs x) ha

theorem wl_out (gs : List BinaryGate) (x : List Bool) (a : ℕ)
    (ha : x.length + gs.length ≤ a) : (wl gs x).getD a false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wl_length]; omega)]; rfl

/-! ## Counting kept gates -/

section Engine

variable (n : ℕ) (gs : List BinaryGate) (keep pol : ℕ → Bool) (f : ℕ → Bool → Bool) (v : ℕ → ℕ)

/-- Number of kept gates among the first `k`. -/
def cnt (k : ℕ) : ℕ := ((List.range k).filter (fun j => keep (n + j))).length

theorem cnt_succ (k : ℕ) : cnt n keep (k + 1) = cnt n keep k + if keep (n + k) then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append]
  cases h : keep (n + k) <;> simp [h]

theorem cnt_mono {a b : ℕ} (h : a ≤ b) : cnt n keep a ≤ cnt n keep b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [cnt_succ]; omega

theorem cnt_lt {a b : ℕ} (h : a < b) (hk : keep (n + a) = true) : cnt n keep a < cnt n keep b := by
  have := cnt_mono n keep (Nat.succ_le_of_lt h)
  rw [cnt_succ, if_pos hk] at this; omega

/-- New index of a kept wire. -/
def nidx (u : ℕ) : ℕ := if u < n then u else n + cnt n keep (u - n)

theorem nidx_lt (w j : ℕ) (hw : w < n + j) (hk : keep w = true) :
    nidx n keep w < n + cnt n keep j := by
  unfold nidx
  split_ifs with h
  · omega
  · have := cnt_lt n keep (a := w - n) (b := j) (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
    omega

/-- What the rebuilt gate `j` makes of the value `p` it reads for the old wire `a`. -/
def rdf (j a : ℕ) (p : Bool) : Bool := if a < n + j then f a (pol (v a) ^^ p) else false

/-- A dummy gate. -/
def dg : BinaryGate := ⟨fun _ _ => false, 0, 0⟩

/-- The rebuilt gate for old gate `j`. -/
def ngate (j : ℕ) : BinaryGate :=
  ⟨fun p q => pol (n + j) ^^ (gs.getD j dg).op (rdf n pol f v j (gs.getD j dg).left p)
      (rdf n pol f v j (gs.getD j dg).right q),
    nidx n keep (v (gs.getD j dg).left), nidx n keep (v (gs.getD j dg).right)⟩

/-- The kept gates, rebuilt. -/
def ngates : List BinaryGate :=
  ((List.range gs.length).filter (fun j => keep (n + j))).map (ngate n gs keep pol f v)

theorem ngates_length : (ngates n gs keep pol f v).length = cnt n keep gs.length := by
  simp [ngates, cnt]

theorem filter_range_split (p : ℕ → Bool) (j m : ℕ) (hj : j < m) (hp : p j = true) :
    ∃ L, (List.range m).filter p = (List.range j).filter p ++ j :: L := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - j - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.filter_append, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, hp, if_true, List.append_assoc,
    List.singleton_append]
  exact ⟨_, rfl⟩

theorem ngates_get (j : ℕ) (hj : j < gs.length) (hk : keep (n + j) = true) :
    ∃ h : cnt n keep j < (ngates n gs keep pol f v).length,
      (ngates n gs keep pol f v)[cnt n keep j] = ngate n gs keep pol f v j := by
  obtain ⟨L, hL⟩ := filter_range_split (fun j => keep (n + j)) j gs.length hj hk
  have hlen : cnt n keep j < (ngates n gs keep pol f v).length := by
    rw [ngates_length]; exact cnt_lt n keep hj hk
  refine ⟨hlen, ?_⟩
  simp only [ngates, List.getElem_map]
  simp only [ngates, cnt] at hlen ⊢
  simp [hL]

/-- **Engine.** If every wire `u` equals `f u` of the wire `v u` on input `y`, every read of a
kept gate goes to a kept earlier wire or through a constant `f`, kept inputs agree on `x` and
`y`, and `pol` vanishes on inputs, then each kept wire `u` reappears at `nidx u` in the rebuilt
circuit on `x`, xored with `pol u`. -/
theorem compress_wire (hpol : ∀ u < n, pol u = false)
    (hread : ∀ j (hj : j < gs.length), keep (n + j) = true → ∀ a,
      (a = gs[j].left ∨ a = gs[j].right) → a < n + j →
        (keep (v a) = true ∧ v a < n + j) ∨ ∀ p q, f a p = f a q)
    (y x : List Bool) (hy : y.length = n) (hx : x.length = n)
    (hxy : ∀ u < n, keep u = true → x.getD u false = y.getD u false)
    (hsem : ∀ u < n + gs.length, (wl gs y).getD u false = f u ((wl gs y).getD (v u) false)) :
    ∀ u, keep u = true → u < n + gs.length →
      (wl (ngates n gs keep pol f v) x).getD (nidx n keep u) false =
        (pol u ^^ (wl gs y).getD u false) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro hk hu
  by_cases hun : u < n
  · simp only [nidx, if_pos hun, hpol u hun, Bool.false_xor]
    rw [wl_input _ _ _ (by omega), wl_input _ _ _ (by omega), hxy u hun hk]
  obtain ⟨j, rfl⟩ : ∃ j, u = n + j := ⟨u - n, by omega⟩
  have hj : j < gs.length := by omega
  obtain ⟨hlen, hget⟩ := ngates_get n gs keep pol f v j hj hk
  have hni : nidx n keep (n + j) = x.length + cnt n keep j := by
    simp [nidx, hx]
  rw [hni, wl_gate _ _ _ hlen, hget]
  have hy' : (wl gs y).getD (n + j) false = _ := hy ▸ wl_gate gs y j hj
  rw [hy']
  have hgd : gs.getD j dg = gs[j] := by simp [List.getD_eq_getElem?_getD, hj]
  -- each read agrees
  have key : ∀ a, (a = gs[j].left ∨ a = gs[j].right) →
      rdf n pol f v j a (rd (ngates n gs keep pol f v) x (cnt n keep j) (nidx n keep (v a)))
        = rd gs y j a := by
    intro a ha
    unfold rdf rd
    rw [hx, hy]
    by_cases han : a < n + j
    · simp only [han, if_true]
      rw [hsem a (by omega)]
      rcases hread j hj hk a ha han with ⟨hva, hvlt⟩ | hc
      · have hlt := nidx_lt n keep (v a) j hvlt hva
        simp only [hlt, if_true]
        rw [ih (v a) (by omega) hva (by omega)]
        simp
      · exact hc _ _
    · simp only [han, if_false]
  simp only [ngate, hgd]
  rw [key _ (Or.inl rfl), key _ (Or.inr rfl)]

/-- New output wire. -/
def nout (out : ℕ) : ℕ :=
  if out < n + gs.length ∧ (f out true || f out false) = true then nidx n keep (v out)
  else n + (ngates n gs keep pol f v).length

/-- **Engine, output form.** -/
theorem compress_eval (hpol : ∀ u < n, pol u = false)
    (hread : ∀ j (hj : j < gs.length), keep (n + j) = true → ∀ a,
      (a = gs[j].left ∨ a = gs[j].right) → a < n + j →
        (keep (v a) = true ∧ v a < n + j) ∨ ∀ p q, f a p = f a q)
    (out : ℕ)
    (hout : out < n + gs.length → (∀ b, f out b = false) ∨
      ((∀ b, f out b = (pol (v out) ^^ b)) ∧ keep (v out) = true ∧ v out < n + gs.length))
    (y x : List Bool) (hy : y.length = n) (hx : x.length = n)
    (hxy : ∀ u < n, keep u = true → x.getD u false = y.getD u false)
    (hsem : ∀ u < n + gs.length, (wl gs y).getD u false = f u ((wl gs y).getD (v u) false)) :
    (BinaryCircuit.mk (ngates n gs keep pol f v) (nout n gs keep pol f v out)).eval x =
      (BinaryCircuit.mk gs out).eval y := by
  simp only [BinaryCircuit.eval, wires_eq]
  have hnone : (wl (ngates n gs keep pol f v) x).getD
      (n + (ngates n gs keep pol f v).length) false = false :=
    wl_out _ _ _ (by omega)
  by_cases ho : out < n + gs.length
  · rcases hout ho with hc | ⟨hf, hkv, hvl⟩
    · have : (f out true || f out false) = false := by simp [hc]
      simp only [nout, this, Bool.false_eq_true, and_false, ↓reduceIte, hnone]
      rw [hsem out ho, hc]
    · have : (f out true || f out false) = true := by
        rw [hf, hf]; cases pol (v out) <;> rfl
      simp only [nout, this, ho, and_self, if_true]
      rw [compress_wire n gs keep pol f v hpol hread y x hy hx hxy hsem _ hkv hvl, hsem out ho, hf]
  · simp only [nout, ho, false_and, if_false, hnone]
    rw [wl_out _ _ _ (by omega)]

end Engine

end PEqualNP.MetaComplexity.BinRestrict
