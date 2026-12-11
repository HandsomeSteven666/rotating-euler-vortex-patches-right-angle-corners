import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Set
namespace VortexM2

def logTaylorRat (q : ℚ) (n : ℕ) : ℚ :=
  -(Finset.range n).sum fun i => (1-q)^(i+1)/((i:ℚ)+1)

theorem rational_log_taylor_error {q : ℚ} (hq : (q:ℝ)∈Icc (1/2:ℝ) (3/2))
    (n : ℕ) : |Real.log (q:ℝ)-(logTaylorRat q n:ℝ)|≤(1/2:ℝ)^n := by
  have hq' : |1-(q:ℝ)|≤1/2 := abs_le.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have h0 := Real.abs_log_sub_add_sum_range_le (hq'.trans_lt (by norm_num)) n
  rw [show (1:ℝ)-(1-(q:ℝ))=(q:ℝ) by ring] at h0
  unfold logTaylorRat
  push_cast
  rw [sub_neg_eq_add,add_comm]
  refine h0.trans ?_
  have hden : 0<1-|1-(q:ℝ)| := by linarith
  apply (div_le_iff₀ hden).2
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hq' (n+1)
  rw [pow_succ] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left (by linarith : (1/2:ℝ)≤1-|1-(q:ℝ)|) (pow_nonneg (by norm_num) _))

theorem rational_log_taylor_of_enclosure {q : ℚ} {x l u : ℝ}
    (hq : (q:ℝ)∈Icc (1/2:ℝ) (3/2)) (hl : 0<l)
    (hx : x∈Icc l u) (hqr : (q:ℝ)∈Icc l u) (n : ℕ) :
    |Real.log x-(logTaylorRat q n:ℝ)|≤(u-l)/l+(1/2:ℝ)^n := by
  have hq0 : 0<(q:ℝ) := hl.trans_le hqr.1
  have hx0 : 0<x := hl.trans_le hx.1
  have one_side {a b : ℝ} (ha : a∈Icc l u) (hb : b∈Icc l u) :
      Real.log a-Real.log b≤(u-l)/l := by
    have hb0 : 0<b := hl.trans_le hb.1
    rw [←Real.log_div (hl.trans_le ha.1).ne' hb0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (hl.trans_le ha.1) hb0)
    have he : a/b-1=(a-b)/b := by field_simp
    rw [he] at h
    refine h.trans ((div_le_div_of_nonneg_right (by linarith [ha.2,hb.1] : a-b≤u-l) hb0.le).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith [ha.1,ha.2]) hl hb.1
  have hd : |Real.log x-Real.log (q:ℝ)|≤(u-l)/l :=
    abs_le.mpr ⟨by linarith [one_side hqr hx],one_side hx hqr⟩
  have he : Real.log x-(logTaylorRat q n:ℝ) =
      (Real.log x-Real.log (q:ℝ))+(Real.log (q:ℝ)-(logTaylorRat q n:ℝ)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hd (rational_log_taylor_error hq n))

#print axioms rational_log_taylor_of_enclosure
end VortexM2
