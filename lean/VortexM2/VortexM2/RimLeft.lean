import VortexM2.RimLines
import VortexM2.RimFormula
import VortexM2.RatElementaryEval

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem at_top (hy : RegularY y) (s : ℝ) : 0 < Real.cosh (roof-y)+Real.cos s := by
  linarith only [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (sub_pos.mpr hy.2.1).ne']

theorem pair_low (hd : Edge d) (hs : 0 ≤ Real.cos s) (hc : 1 ≤ c) (h : c ≤ Real.cosh v) :
    Real.log (c-1/10+Real.cos s) ≤ logs d v s := by
  have hi : 0 < c-1/10+Real.cos s := by linarith
  have ha := (RatInterval.abs_cos_sub_bound (s-d) (s-Real.pi)).trans
    (show |s-d-(s-Real.pi)| ≤ 1/10 by rw [abs_le];constructor <;> linarith [hd.1,hd.2])
  have hb := (RatInterval.abs_cos_sub_bound (s+d) (s+Real.pi)).trans
    (show |s+d-(s+Real.pi)| ≤ 1/10 by rw [abs_le];constructor <;> linarith [hd.1,hd.2])
  rw [Real.cos_sub_pi,abs_le] at ha
  rw [Real.cos_add_pi,abs_le] at hb
  have hl : c-1/10+Real.cos s ≤ kernelN (s-d) v := by rw [kernelN];linarith
  have hu : c-1/10+Real.cos s ≤ kernelN (s+d) v := by rw [kernelN];linarith
  unfold Five.logs
  linarith only [Real.log_le_log hi hl,Real.log_le_log hi hu]

theorem point_left (ha : Edge a) (hb : Edge b) (hy : RegularY y) (hl : y < low)
    (hs : s ∈ Icc 0 (Real.pi/2)) :
    27/10 * Real.cos s - 5/3 ≤ Q a b y s := by
  have hx : Real.cos s ∈ Icc 0 1 := ⟨Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.1,Real.pi_pos],hs.2⟩,Real.cos_le_one _⟩
  have hw := pair_low ha hx.1 le_rfl (Real.one_le_cosh (low-y))
  have hv := pair_low hb hx.1 (by norm_num : (1:ℝ) ≤ 27/25)
    (back (x := high-y) (by unfold low at hl;unfold high;linarith))
  rw [show (1:ℝ)-1/10=9/10 by norm_num] at hw
  rw [show (27:ℝ)/25-1/10=49/50 by norm_num] at hv
  have hc := cosh3 (show |y| ≤ low by rw [abs_of_pos hy.1];exact hl.le)
  have hk := cosh5 (show |roof-y| ≤ roof by
    rw [abs_of_pos (sub_pos.mpr hy.2.1)];linarith [hy.1])
  have hd := tangents (kernelN_angle_pos hy.1.ne' s) (show kernelN s y ≤ 31/25-Real.cos s from sub_le_sub_right hc _)
    (at_top hy s) (add_le_add hk (le_refl (Real.cos s)))
  unfold Q
  linarith only [hw,hv,hd,line1 hx,line2 hx,hx.1]

theorem initial (ha : Edge a) (hb : Edge b) (hy : RegularY y) (hl : y < low)
    (hr : r ∈ Icc 0 (Real.pi/2)) : 0 ≤ ∫ s in (0:ℝ)..r, Q a b y s := by
  have hi := Real.continuous_cos.intervalIntegrable (μ := volume) 0 r
  have hj := (continuous_const (y := (5/3:ℝ))).intervalIntegrable (μ := volume) 0 r
  have he := intervalIntegral.integral_mono_on hr.1 ((hi.const_mul (27/10)).sub hj)
    ((ct a b hy).intervalIntegrable _ _)
    (fun s hs => point_left ha hb hy hl ⟨hs.1,hs.2.trans hr.2⟩)
  rw [intervalIntegral.integral_sub (hi.const_mul _) hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x) hi,
    Real.sin_zero,intervalIntegral.integral_const,smul_eq_mul] at he
  have hh : (5/3:ℝ) ≤ 27/10*(2/Real.pi) := by
    rw [← mul_div_assoc,le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  linarith only [he,mul_le_mul_of_nonneg_right hh hr.1,Real.mul_le_sin hr.1 hr.2]

end
end VortexM2.Rim
