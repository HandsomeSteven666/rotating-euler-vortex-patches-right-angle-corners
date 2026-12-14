import VortexM2.CapWall
import VortexM2.WallEnd

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
theorem twelve (hm : 12 ≤ m) : capFor m = 4 := by
  simp only [capFor,if_neg (by omega : ¬m ≤ 8),if_neg (by omega : m ≠ 9),
    if_neg (by omega : m ≠ 10),if_neg (by omega : m ≠ 11)]

theorem weight12 : weight 12 4 ∈ Icc (1/2) (31/60) := by
  have hh : 60/31 ≤ Real.exp (2/3) := by
    calc
      _ ≤ ((97:ℝ)/96)^64 := by norm_num
      _ ≤ (Real.exp (1/96))^64 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1/96)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hu := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp two_thirds_lt_log_two
  rw [weight,show -(2/((12:ℕ):ℝ))*4 = -(2/3) by norm_num,Real.exp_neg,← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) hu.le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)⟩

theorem A12 : height 12 4 ≤ 3 := by
  unfold height
  norm_num
  linarith [weight12.1]

theorem R12 : 5 ≤ rectPotential (2/((12:ℕ):ℝ)) 4 := by
  have h := Vertical.rect_id (by decide : 1 ≤ 12) 4
  unfold height at h
  norm_num at h ⊢
  linarith [weight12.2]

theorem log_zero (h : 0 < y) : Real.log (kernelN 0 y) ≤ y-Real.log 2 := by
  have hn := kernelN_angle_pos h.ne' 0
  rw [show y-Real.log 2 = Real.log (Real.exp y/2) by rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]]
  apply Real.log_le_log hn
  rw [kernelN,Real.cos_zero,Real.cosh_eq]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)]

theorem N_form (y : ℝ) :
    kernelN Real.pi y = (1+Real.exp y)^2/(Real.exp y*2) := by
  rw [kernelN,Real.cos_pi,Real.cosh_eq,Real.exp_neg]
  field_simp
  ring

theorem U_form (y : ℝ) : kernelU Real.pi y = 2*(1-1/(1+Real.exp y)) := by
  rw [kernelU,N_form,Real.sinh_eq,Real.exp_neg]
  field_simp
  ring

theorem log_form (y : ℝ) :
    Real.log (kernelN Real.pi y) = 2*Real.log (1+Real.exp y)-y-Real.log 2 := by
  rw [N_form,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  push_cast
  ring

theorem Ul (y : ℝ) (hy : 0 ≤ y) : 0 ≤ kernelU Real.pi y :=
  add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy) (Npi _).le)

theorem B_floor (hy : y ∈ Ico 0 4) : -2 ≤ B (height 12 4) 4 y := by
  have ht := mul_le_mul_of_nonneg_right A12 (Ul y hy.1)
  have hl : (1:ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<3)]
    linarith [Wall.exp_one]
  have hw := Real.log_le_sub_one_of_pos (show 0 < 3/(1+Real.exp y) by positivity)
  rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by positivity)] at hw
  rw [U_form] at ht
  rw [B,log_form,U_form]
  simp only [div_eq_mul_inv] at hw ht ⊢
  linarith only [ht,hl,hw,log_zero (sub_pos.mpr hy.2)]
#print axioms B_floor

end
end VortexM2.Barrier
