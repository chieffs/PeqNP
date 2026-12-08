import PEqualNP.Library.L092
import PEqualNP.Library.L095
import PEqualNP.Library.Universal.Padding
import PEqualNP.Library.Universal.SStepCPT
import PEqualNP.Library.Machines.LenLE

/-!
# P = NP gives EXP = NEXP (padding)

* `exp_sub_nexp`: EXP ⊆ NEXP. The verifier reads `1^|w| 0 x` and runs the polynomial-time decider
  of the padded language (L092); the witness is `1^(2^(|x|^k)+k)`.
* `padded_nexp_np`: a NEXP language, padded in front, is in NP. The verifier checks the format
  (`padF`), that the witness is no longer than the padding, then runs the NEXP verifier on
  `(dropN s, w)`.
* `unpad_exp`: if the padded language is in P, the language is in EXP (L095: pad, then decide).
-/

namespace OGPad

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

local notation "CPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

local notation "CPP" =>
  ComputableInPolyTime encodePair (fun x : List Bool => x)

theorem cptX {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

/-- The padding of `x` with exponent `k`. -/
def pad (k : ℕ) (x : List Bool) : List Bool :=
  List.replicate (2 ^ (x.length ^ k) + k) true ++ false :: x

theorem pad_def (k : ℕ) (x : List Bool) :
    pad k x = un (2 ^ (x.length ^ k) + k) ++ false :: x := rfl

theorem dropN_pad (k : ℕ) (x : List Bool) : dropN (pad k x) = x := by
  rw [pad_def]; exact dropN_un _ _

theorem hd_pad (k : ℕ) (x : List Bool) : hd (pad k x) = un (2 ^ (x.length ^ k) + k) := by
  rw [pad_def]; exact hd_un _ _

theorem pad_inj {k : ℕ} {x y : List Bool} (h : pad k x = pad k y) : x = y := by
  have := congrArg dropN h
  rwa [dropN_pad, dropN_pad] at this

theorem un_false_inj {a b : ℕ} {x y : List Bool} (h : un a ++ false :: x = un b ++ false :: y) :
    a = b ∧ x = y := by
  have h1 := congrArg dropN h
  have h2 := congrArg (fun s => (hd s).length) h
  rw [dropN_un, dropN_un] at h1
  simp only [hd_un, un_length] at h2
  exact ⟨h2, h1⟩

/-! ### EXP ⊆ NEXP -/

/-- `(x, w) ↦ 1^|w| 0 x` in polynomial time. -/
theorem cpt_onesPad : CPP (fun p : List Bool × List Bool => un p.2.length ++ false :: p.1) := by
  have hm : CPT (fun w : List Bool => un w.length) :=
    cptX (cpt_mulU2 (cpt_const [true]) Machines.cpt_id) (fun w => by simp [mulU])
  have hc : CPT (fun x : List Bool => false :: x) :=
    cptX (cpt_cons1 false Machines.cpt_id) (fun _ => rfl)
  exact cptX (Machines.cpt_comp (Machines.cpt_comp cpt_swap
    (Machines.cpt_comp (cpt_first hm) (cpt_second hc))) cpt_append) (fun _ => rfl)

theorem exp_sub_nexp : EXP ⊆ NEXP := by
  rintro L ⟨k, hk⟩
  obtain ⟨g, hg, hgc⟩ := PEqualNP.Library.L092 L k hk
  refine ⟨{p | g (un p.2.length ++ false :: p.1) = true}, k,
    ⟨_, fun p => Iff.rfl, Machines.cpt_comp cpt_onesPad hgc⟩, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨un (2 ^ (x.length ^ k) + k), by simp, ?_⟩
    show g _ = true
    rw [← hg]
    simp only [un_length]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨w, -, hw⟩
    have hw' : g (un w.length ++ false :: x) = true := hw
    obtain ⟨y, hy, he⟩ := (hg _).2 hw'
    have := un_false_inj (b := 2 ^ (y.length ^ k) + k) he
    rw [this.2]
    exact hy

/-! ### A NEXP language, padded, is in NP -/

/-- Select on a flag, on pairs. -/
theorem cpt_selP {F a b : List Bool × List Bool → List Bool}
    (hF : CPP F) (ha : CPP a) (hb : CPP b) : CPP (fun p => sel (F p) (a p) (b p)) := by
  refine cptX (Machines.cpt_comp (cpt_pairG (Machines.cpt_comp (cpt_pairG hF ha) cpt_ifEmpty)
    (Machines.cpt_comp (cpt_pairG hF hb) cpt_ifNonempty)) cpt_append) ?_
  intro p
  by_cases h : F p = [] <;> simp [sel, h]

/-- The format flag of a pair (padded string, witness): empty exactly when the string is padded
and the witness is no longer than the padding. -/
def flag (k : ℕ) (p : List Bool × List Bool) : List Bool :=
  padF k p.1 ++ (if (true :: hd p.1).length ≤ p.2.length then [true] else [])

theorem cpt_flag (k : ℕ) : CPP (flag k) := by
  have h1 : CPP (fun p : List Bool × List Bool => padF k p.1) :=
    Machines.cpt_comp cpt_fst (cpt_padF k)
  have hh : CPT (fun y : List Bool => true :: hd y) := cpt_cons1 true cpt_hd
  have hq : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.2, true :: hd p.1)) :=
    cpt_pairG cpt_snd (Machines.cpt_comp (f := fun p : List Bool × List Bool => p.1)
      (g := fun y : List Bool => true :: hd y) cpt_fst hh)
  have hb : ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => decide ((true :: hd p.1).length ≤ p.2.length)) :=
    Machines.cpt_comp hq LenCmp.lenLE_polyTime
  exact cptX (Machines.cpt_comp (cpt_pairG h1 (cpt_bitFlag hb)) cpt_append)
    (fun p => by simp [flag])

theorem flag_nil (k : ℕ) (s w : List Bool) :
    flag k (s, w) = [] ↔ padF k s = [] ∧ w.length ≤ (hd s).length := by
  simp only [flag, List.append_eq_nil_iff, List.length_cons]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    rw [if_pos (by omega)] at h2
    exact List.cons_ne_nil _ _ h2
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [if_neg (by omega)]⟩

theorem padded_nexp_np (L : Language Bool) (hL : L ∈ NEXP) :
    ∃ k, ({s | ∃ x, x ∈ L ∧ s = pad k x} : Language Bool) ∈ NP := by
  obtain ⟨R, k, ⟨r, hr, hrc⟩, hmem⟩ := hL
  refine ⟨k, {p | flag k p = [] ∧ (dropN p.1, p.2) ∈ R}, Polynomial.X, ?_, fun s => ?_⟩
  · by_cases hR : ∃ q₀ : List Bool × List Bool, q₀ ∉ R
    · obtain ⟨⟨x₀, w₀⟩, hq₀⟩ := hR
      have hr₀ : r (x₀, w₀) ≠ true := fun hh => hq₀ ((hr _).2 hh)
      have hG : ComputableInPolyTime encodePair encodePair (fun p : List Bool × List Bool =>
          (sel (flag k p) (dropN p.1) x₀, sel (flag k p) p.2 w₀)) :=
        cpt_pairG (cpt_selP (cpt_flag k) (Machines.cpt_comp cpt_fst cpt_dropN)
            (Machines.cpt_comp cpt_fst (cpt_const x₀)))
          (cpt_selP (cpt_flag k) cpt_snd (Machines.cpt_comp cpt_fst (cpt_const w₀)))
      refine ⟨_, fun p => ?_, Machines.cpt_comp hG hrc⟩
      show _ ↔ r (sel (flag k p) (dropN p.1) x₀, sel (flag k p) p.2 w₀) = true
      by_cases hF : flag k p = []
      · simp only [hF, sel_nil, true_and, Set.mem_ofPred_eq]
        exact hr _
      · have e1 : sel (flag k p) (dropN p.1) x₀ = x₀ := by simp [sel, hF]
        have e2 : sel (flag k p) p.2 w₀ = w₀ := by simp [sel, hF]
        rw [e1, e2]
        simp only [Set.mem_ofPred_eq, hF, false_and, false_iff]
        exact hr₀
    · have hall : ∀ q, q ∈ R := fun q => by
        by_contra hq
        exact hR ⟨q, hq⟩
      refine ⟨fun p => (flag k p).isEmpty, fun p => ?_,
        Machines.cpt_comp (cpt_flag k) cpt_isEmpty⟩
      simp only [Set.mem_ofPred_eq, List.isEmpty_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hall _⟩⟩
  · constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hwR⟩ := (hmem x).1 hx
      refine ⟨w, ?_, ?_⟩
      · simp only [Polynomial.eval_X, pad, List.length_append, List.length_replicate,
          List.length_cons]
        omega
      · refine ⟨(flag_nil k _ _).2 ⟨?_, ?_⟩, ?_⟩
        · exact padF_pad k x
        · rw [hd_pad, un_length]; exact hw
        · rw [dropN_pad]; exact hwR
    · rintro ⟨w, -, hF, hwR⟩
      obtain ⟨h1, h2⟩ := (flag_nil k s w).1 hF
      have hs := (padF_nil_iff k s).1 h1
      have hs' : s = pad k (dropN s) := hs
      refine ⟨dropN s, (hmem _).2 ⟨w, ?_, hwR⟩, hs'⟩
      have : hd s = un (2 ^ ((dropN s).length ^ k) + k) := by
        conv_lhs => rw [hs']
        exact hd_pad k _
      rw [this, un_length] at h2
      exact h2

/-! ### Unpadding -/

theorem unpad_exp (L : Language Bool) (k : ℕ)
    (h : ({s | ∃ x, x ∈ L ∧ s = pad k x} : Language Bool) ∈ P) : L ∈ EXP := by
  obtain ⟨g, hg, hgc⟩ := h
  obtain ⟨j, hj⟩ := PEqualNP.Library.L095 k (fun z => z) (fun _ => []) (fun q => g q.1)
    Machines.cpt_id (cpt_const []) (Machines.cpt_comp cpt_fst hgc)
  refine ⟨j, _, fun z => ?_, hj⟩
  show z ∈ L ↔ g (pad k z) = true
  rw [← hg]
  constructor
  · intro hz; exact ⟨z, hz, rfl⟩
  · rintro ⟨x, hx, he⟩
    rw [pad_inj he]; exact hx

theorem main : PEqualNP.Library.P = PEqualNP.Library.NP →
    PEqualNP.Library.EXP = PEqualNP.Library.NEXP := by
  intro hPNP
  refine Set.Subset.antisymm exp_sub_nexp ?_
  intro L hL
  obtain ⟨k, hk⟩ := padded_nexp_np L hL
  rw [← hPNP] at hk
  exact unpad_exp L k hk

end OGPad
