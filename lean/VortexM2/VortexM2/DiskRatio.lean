import VortexM2.DiskLog

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

def ratio (A : Poly) (u : ℝ) (Z : ℂ) :=
  ((u:ℂ)*sample A u Z - q A Z) / ((u:ℂ)-1)

theorem ratio_holo (A : Poly) (hu : u ∈ span) (hn : u ≠ 1) (hz : parameter Z) :
    AnalyticAt ℂ (ratio A u) Z := by
  have hp : (u:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  exact ((analyticAt_const.mul (sample_holo A hu hz)).sub (q_holo A Z)).div analyticAt_const hp

theorem ratio_bound (ht : audit A = true) (hu : u ∈ span) (hn : u ≠ 1) (hz : parameter Z) :
    ‖ratio A u Z - 1‖ ≤ 1/25 := by
  have hp : (u:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have he : ratio A u Z - 1 = q A Z - 1 +
      ((u:ℂ)*(sample A u Z - q A Z))/((u:ℂ)-1) := by
    unfold ratio
    field_simp
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (q_error ht (in_region hz))
    (show ‖((u:ℂ)*(sample A u Z - q A Z))/((u:ℂ)-1)‖ ≤ 3/200 from ?_)).trans (by norm_num))
  rw [norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr hp),← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (positive hu)]
  linarith only [mul_le_mul_of_nonneg_left (sample_diff ht hu hz) (positive hu).le,
    log_product hu,abs_nonneg (u-1)]

theorem q_real (A : Poly) (z : ℝ) :
    q A z = (mellinQ (centerPolynomial (Density.decode A)) z : ℂ) := by
  rw [q,poly_real,mellinQ]
  push_cast
  rfl

theorem sample_real (A : Poly) (u z : ℝ) :
    sample A u z = (Flat.profile (centerPolynomial (Density.decode A)) z u : ℂ) := by
  have he : shift z (Real.log u) = (Bridge.shift z (Real.log u):ℂ) := by
    simp [shift,Bridge.shift]
  rw [sample,he,q_real,Flat.profile]

end
end VortexM2.Disk
