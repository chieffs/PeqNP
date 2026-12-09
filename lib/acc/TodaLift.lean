import Mathlib

/-!
# Toda lift: an integer polynomial of degree 2s-1 that sends residue 0 to 0 and 1 to 1 mod m^s

`todaLift s a = 1 - (1 - a)^s * ∑_{i<s} C(s-1+i, i) a^i`.
If `m ∣ a` then `m^s ∣ todaLift s a`; if `m ∣ a - 1` then `m^s ∣ todaLift s a - 1`.
This is piece (2) (the Toda amplification step) of the BT-RESIDUE-STEP answer posted by
lizthegrey; the construction is from Toda (1991) and Beigel–Tarui (1994).
Uses Mathlib's `PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one`
((1-X)^{-(d+1)} = ∑ C(d+n,d) X^n).
-/

open Polynomial Finset

/-- The truncated series `∑_{i<s} C(s-1+i, i) X^i` (first `s` terms of `(1-X)^{-s}`). -/
noncomputable def todaQ (s : ℕ) : ℤ[X] :=
  ∑ i ∈ range s, C (((s - 1 + i).choose i : ℕ) : ℤ) * X ^ i

/-- The Toda lift as an integer function. -/
def todaLift (s : ℕ) (a : ℤ) : ℤ :=
  1 - (1 - a) ^ s * ∑ i ∈ range s, (((s - 1 + i).choose i : ℕ) : ℤ) * a ^ i

lemma todaQ_coeff (d k : ℕ) :
    (todaQ (d + 1)).coeff k = if k < d + 1 then (((d + k).choose d : ℕ) : ℤ) else 0 := by
  simp only [todaQ, finsetSum_coeff, coeff_C_mul_X_pow, add_tsub_cancel_right,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> simp
  exact Nat.choose_symm_add.symm

/-- Core identity: `X^s ∣ 1 - (1-X)^s * todaQ s` in `ℤ[X]`. -/
theorem X_pow_dvd_one_sub_todaQ (s : ℕ) : (X : ℤ[X]) ^ s ∣ 1 - (1 - X) ^ s * todaQ s := by
  rcases s with _ | d
  · simp
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [← Polynomial.coeff_coe]
  set V : PowerSeries ℤ := PowerSeries.mk fun n => (((d + n).choose d : ℕ) : ℤ)
  have hV : V * (1 - PowerSeries.X) ^ (d + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  -- `V - todaQ` has no terms below degree `d+1`
  have hdvd : (PowerSeries.X : PowerSeries ℤ) ^ (d + 1) ∣ V - (todaQ (d + 1) : PowerSeries ℤ) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe, todaQ_coeff, if_pos hk, PowerSeries.coeff_mk, sub_self]
  have key : (((1 - (1 - X) ^ (d + 1) * todaQ (d + 1) : ℤ[X])) : PowerSeries ℤ)
      = (1 - PowerSeries.X) ^ (d + 1) * (V - (todaQ (d + 1) : PowerSeries ℤ)) := by
    push_cast
    rw [mul_sub, mul_comm _ V, hV]
  rw [key]
  obtain ⟨g, hg⟩ := hdvd
  rw [hg, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hm)]

lemma todaLift_eq_eval (s : ℕ) (a : ℤ) :
    todaLift s a = (1 - (1 - X) ^ s * todaQ s).eval a := by
  simp [todaLift, todaQ, eval_finsetSum]

/-- `a^s` divides the Toda lift of `a`. -/
theorem pow_dvd_todaLift (s : ℕ) (a : ℤ) : a ^ s ∣ todaLift s a := by
  obtain ⟨g, hg⟩ := X_pow_dvd_one_sub_todaQ s
  rw [todaLift_eq_eval, hg, eval_mul, eval_pow, eval_X]
  exact dvd_mul_right _ _

/-- Residue 0 is lifted to residue 0: `m ∣ a → m^s ∣ todaLift s a`. -/
theorem todaLift_dvd_of_dvd {s : ℕ} {a m : ℤ} (h : m ∣ a) : m ^ s ∣ todaLift s a :=
  (pow_dvd_pow_of_dvd h s).trans (pow_dvd_todaLift s a)

/-- Residue 1 is lifted to residue 1: `m ∣ a - 1 → m^s ∣ todaLift s a - 1`. -/
theorem todaLift_sub_one_dvd_of_dvd {s : ℕ} {a m : ℤ} (h : m ∣ a - 1) :
    m ^ s ∣ todaLift s a - 1 := by
  have h' : m ^ s ∣ (1 - a) ^ s := pow_dvd_pow_of_dvd (by rw [← neg_sub]; exact h.neg_right) s
  have : todaLift s a - 1 = -((1 - a) ^ s * ∑ i ∈ range s, (((s - 1 + i).choose i : ℕ) : ℤ) * a ^ i) := by
    simp [todaLift]
  rw [this]
  exact (h'.mul_right _).neg_right
