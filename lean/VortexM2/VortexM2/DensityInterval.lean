import VortexM2.DensityPrimitive

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem start_mem : centerZ Tail.cut ∈ Icc (0:ℝ) (1/44) := by
  have ht : Real.log Tail.cut = -64 * Real.log 2 := by
    rw [Tail.cut,Real.log_zpow]
    push_cast
    rfl
  have hb : 44 ≤ ell Tail.cut := by
    rw [Bridge.split cp,ht]
    have hh := fac_bounds cp
    linarith only [Real.log_two_gt_d9,Real.log_nonpos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans hh.1) hh.2,
      Real.log_nonneg (by linarith only [Real.pi_gt_three] : 1 ≤ Real.pi)]
  refine ⟨(zmem cp).1,?_⟩
  rw [z_eq cp,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hb

theorem interval (hg : Frame P G Y) (hv : Certified P H)
    (ha : a ∈ Icc (0:ℝ) (1/44)) (hb : b ∈ Icc (0:ℝ) (1/44)) :
    |(primitive0 P b - primitive0 P a) - (endpoint H b - endpoint H a)| ≤ 1/10^16 := by
  have hf (x y : ℝ) := (f0_cont hg).intervalIntegrable (μ:=volume) x y
  rw [primitive0,primitive0,intervalIntegral.integral_interval_sub_left (hf _ _) (hf _ _),
    ← integrated,← intervalIntegral.integral_sub (hf a b) ((short_cont H).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hh : ∀ z ∈ uIoc a b, ‖mellinF0 P z - short H z‖ ≤ 1/10^15 := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact hv _ (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hz))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
  have he : |b-a| ≤ 1/44 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  linarith only [he]

end
end VortexM2.Density
