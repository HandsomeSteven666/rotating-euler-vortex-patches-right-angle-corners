import VortexM2.MfoldEnvelope
import VortexM2.TargetBIntegrableAndTails

/-! A common source prefix for actual trace samples and observation rows.
Bounds hold uniformly in the observation angle, away from the first endpoint
cell. The only logarithmic singularity in this prefix is at the origin. -/
open Set MeasureTheory
namespace VortexM2.Prefix
noncomputable section

def cutoff := (2:ℝ) ^ (-900:ℤ)
def floorD := (2:ℝ) ^ (-360:ℤ)
def err := (2:ℝ) ^ (-880:ℤ)
def major (s : ℝ) := 100000 - 100 * Real.log s
def Wide (d : ℝ) := floorD ≤ d ∧ d ≤ Real.pi

theorem cut_pos : 0 < cutoff := by unfold cutoff; positivity
theorem floor_pos : 0 < floorD := by unfold floorD; positivity
theorem cut_small : cutoff ≤ 1 := by norm_num [cutoff]
theorem cut_pi : cutoff < Real.pi := by linarith [cut_small,Real.pi_gt_three]

theorem log_const : Real.log (Real.cosh 32 + 1) + |Real.log (2/Real.pi^2)| ≤ 45 := by
  have hr : Real.cosh 32 + 1 ≤ Real.exp 33 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-32) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h2 : Real.exp 33 = Real.exp 32 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (32:ℝ)]
  have hu := Real.log_le_log (show 0 < Real.cosh 32 + 1 by linarith [Real.one_le_cosh 32]) hr
  rw [Real.log_exp] at hu
  have hb : 1/8 ≤ 2/Real.pi^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/8) hb
  rw [one_div,Real.log_inv] at h
  have h0 := Real.log_nonpos (by positivity : 0 ≤ 2/Real.pi^2)
    ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  rw [abs_of_nonpos h0]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem angle_log {x y : ℝ} (hx : (2:ℝ)^(-361:ℤ) ≤ |x|) (hπ : |x| ≤ Real.pi)
    (hy : |y| ≤ 32) : |Real.log (kernelN x y)| ≤ 800 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^(-361:ℤ)) hx
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^(-361:ℤ)) hx
  rw [Real.log_zpow,Real.log_abs] at h
  have hh := Real.log_le_sub_one_of_pos hp
  rw [Real.log_abs] at hh
  have hs : |Real.log x| ≤ 361 := by
    push_cast at h
    rw [abs_le]
    constructor <;> linarith [Real.pi_lt_d2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (log_kernelN_abs_bound (abs_pos.mp hp) hπ (by norm_num) hy).trans
    (by linarith [log_const])

theorem kernels {d s t y : ℝ} (hd : Wide d) (hs : s ∈ Ioc 0 cutoff)
    (ht : t ∈ Icc 0 16) (hy : y ∈ Icc 0 16) :
    |Real.log (kernelDplus d t s y) - Real.log (kernelDminus d t s y)| ≤ 1600 ∧
    |kernelW d t s y| ≤ 1800 - 4*Real.log s := by
  have hsd : (2:ℝ)^(-361:ℤ) ≤ d-s := by
    have hh : cutoff + (2:ℝ)^(-361:ℤ) ≤ floorD := by norm_num [cutoff,floorD]
    linarith only [hd.1,hs.2,hh]
  have hπ := hd.2
  have h0 := hs.1
  have hsp := hs.2.trans cut_pi.le
  have hty : |t-y| ≤ 32 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hy.1,hy.2]
  have hn : |Real.log (kernelN s y)| ≤ 45 - 2*Real.log s := by
    have hl := log_kernelN_abs_bound hs.1.ne' (by rw [abs_of_pos h0];exact hsp)
      (by norm_num : (0:ℝ)≤32) (by rw [abs_of_nonneg hy.1]; linarith [hy.2])
    rw [abs_of_nonpos (Real.log_nonpos h0.le (hs.2.trans cut_small))] at hl
    linarith [log_const]
  have hm : |Real.log (kernelDminus d t s y)| ≤ 800 := by
    apply angle_log (x := s-d) _ _ hty
    · exact le_trans (by linarith : (2:ℝ)^(-361:ℤ) ≤ -(s-d)) (neg_le_abs _)
    · rw [abs_le]; constructor <;> linarith [hd.1,floor_pos]
  have hp : |Real.log (kernelDplus d t s y)| ≤ 800 := by
    by_cases h : s+d ≤ Real.pi
    · exact angle_log (x := s+d) ((by linarith : (2:ℝ)^(-361:ℤ) ≤ s+d).trans (le_abs_self _))
        (abs_le.mpr ⟨by linarith [hd.1,floor_pos,Real.pi_pos],h⟩) hty
    · have he : kernelDplus d t s y = kernelN (s+d-2*Real.pi) (t-y) := by
        simp only [kernelDplus,kernelN,Real.cos_sub_two_pi]
      rw [he]
      exact angle_log ((show (2:ℝ)^(-361:ℤ) ≤ -(s+d-2*Real.pi) by linarith).trans
        (neg_le_abs _)) (abs_le.mpr ⟨by linarith,by linarith [Real.pi_pos]⟩) hty
  constructor
  · exact (abs_sub _ _).trans (by linarith)
  unfold kernelW
  rw [abs_le] at hn hm hp ⊢
  constructor <;> linarith [ht.1,ht.2,hn.1,hn.2,hm.1,hm.2,hp.1,hp.2]

theorem major_integral : IntervalIntegrable major volume 0 cutoff ∧
    (∫ s in (0:ℝ)..cutoff, major s) ≤ err := by
  have hi := (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := cutoff)).const_mul (100:ℝ)
  refine ⟨(continuous_const.intervalIntegrable _ _).sub hi,?_⟩
  unfold major
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi,
    intervalIntegral.integral_const_mul,integral_log,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    zero_mul,sub_zero]
  have hl : -900 ≤ Real.log cutoff := by
    rw [cutoff,Real.log_zpow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans (b := 200000 * cutoff) ?_ (by norm_num [cutoff,err])
  nlinarith [cut_pos]

theorem truncate_estimate {F : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hi : IntervalIntegrable F volume 0 Real.pi)
    (h : ∀ s ∈ Ioc 0 cutoff, |F s| ≤ B * major s) :
    |(∫ s in (0:ℝ)..Real.pi, F s) - ∫ s in cutoff..Real.pi, F s| ≤ B * err := by
  have h1 : IntervalIntegrable F volume 0 cutoff :=
    hi.mono_set (by rw [uIcc_of_le cut_pos.le,uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc le_rfl cut_pi.le)
  have h2 : IntervalIntegrable F volume cutoff Real.pi :=
    hi.mono_set (by rw [uIcc_of_le cut_pi.le,uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc cut_pos.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,add_sub_cancel_right]
  refine (intervalIntegral.abs_integral_le_integral_abs cut_pos.le).trans ?_
  refine (intervalIntegral.integral_mono_on_of_le_Ioo cut_pos.le h1.abs
    (major_integral.1.const_mul B) (fun s hs => h s ⟨hs.1,hs.2.le⟩)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left major_integral.2 hb

#print axioms kernels
#print axioms truncate_estimate
end
end VortexM2.Prefix
