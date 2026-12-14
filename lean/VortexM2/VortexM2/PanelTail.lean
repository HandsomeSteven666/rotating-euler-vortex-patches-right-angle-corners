import VortexM2.PanelSum

open Set MeasureTheory
namespace VortexM2.Panels
open Sector Barrier
noncomputable section
variable {m : ℕ} {M A x y u v : ℝ}
theorem cut_pos : 0 < cut := by norm_num [cut]
theorem cut_small : cut ≤ 1 := by norm_num [cut]

theorem log_cut : -16 ≤ Real.log cut := by
  rw [Real.le_log_iff_exp_le cut_pos,Real.exp_neg,← one_div,cut]
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (10000:ℝ) ≤ 2^16 := by norm_num
    _ ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem cap_factor (hm : 1 ≤ m) (hM : M ∈ Icc 4 6) : height m M ∈ Icc 0 6 := by
  have hp : 0 ≤ M := by linarith [hM.1]
  have hb := Vertical.rate_pos hm
  refine ⟨div_nonneg (sub_nonneg.mpr (weight_le m hp)) hb.le,le_trans ?_ hM.2⟩
  rw [height,weight,div_le_iff₀ hb]
  linarith only [Real.add_one_le_exp (-(2/(m:ℝ))*M)]

theorem ratio_le (hM : M ∈ Icc 4 6) (hy : y ∈ Ioo (M-cut) M) :
    Real.log (ratio M y) ∈ Icc 0 (8-Real.log (M-y)) := by
  have ht : 0 < M-y := sub_pos.mpr hy.2
  have hu : M-y ≤ 1 := by linarith [hy.1,cut_small]
  have he := Real.add_one_le_exp (M-y)
  have hp : 0 < Real.exp (M-y)-1 := by linarith
  have h : 1 ≤ Real.exp (M-y)/(Real.exp (M-y)-1) :=
    (one_le_div hp).mpr (by linarith)
  have h' : Real.exp (M-y)/(Real.exp (M-y)-1) ≤ 2/(M-y) := by
    have ht' : 1/(Real.exp (M-y)-1) ≤ 1/(M-y) :=
      one_div_le_one_div_of_le ht (by linarith)
    rw [show Real.exp (M-y)/(Real.exp (M-y)-1) =
        1+1/(Real.exp (M-y)-1) by field_simp]
    exact (add_le_add_left ht' 1).trans (by field_simp; exact div_le_div_of_nonneg_right (by linarith) ht.le)
  have hv := Real.exp_le_exp.mpr hy.2.le
  have hw : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr (by linarith [hM.1])
  refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le (show 1 ≤ 1+Real.exp y by linarith [Real.exp_pos y]) h),?_⟩
  have hh : ratio M y ≤ 2*Real.exp M*(2/(M-y)) :=
    mul_le_mul (by linarith : 1+Real.exp y ≤ 2*Real.exp M) h' (by positivity) (by positivity)
  have hh' := Real.log_le_log (rp hy.2) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num) ht.ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hh'
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),hM.2]

def major (M y : ℝ) := 16 - 2*Real.log (M-y)

theorem major_bound (hm : 1 ≤ m) (hM : M ∈ Icc 4 6) (hy : y ∈ Ioo (M-cut) M) :
    |P m M y| ≤ major M y := by
  have hp : 0 ≤ y := by linarith [hy.1,cut_small,hM.1]
  have hl : Real.log (M-y) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hy.2.le)
    (by linarith [hy.1,cut_small])
  have hu := ratio_le hM hy
  have hf := cap_factor hm hM
  have hv : Real.exp y/(1+Real.exp y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := mul_le_mul hf.2 hv (by positivity) (by norm_num)
  rw [P,abs_mul,abs_of_pos (Vertical.wpos _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (weight_le m hp)).trans
  rw [logs hy.2,major,abs_le]
  constructor <;> linarith only [h,hl,hu.1,hu.2,
    mul_nonneg hf.1 (show 0 ≤ Real.exp y/(1+Real.exp y) by positivity)]
#print axioms major_bound

end
end VortexM2.Panels
