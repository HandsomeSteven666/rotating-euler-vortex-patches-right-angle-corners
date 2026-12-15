import VortexM2.FarQuadAnalytic

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem layer_le (ha : Disk.audit A = true) (hz : Disk.parameter Z)
    (hh : Band h) (hξ : ξ ∈ Icc (0:ℝ) 1) (ht : circle T) :
    ‖layer A Z h ξ T‖ ≤ 128 := by
  let U := (h:ℂ)*T
  have he := core_le (input ha hz hh ht hξ)
  have hc := close (source_close ha hz hh ht)
  have hp : 0 < ‖U‖ := lt_of_lt_of_le (by norm_num) (scale hh ht).1
  have ht' : 7/8*h ≤ ‖U‖ := by
    rw [show U = (h:ℂ)*T from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hh.pos,mul_comm]
    exact mul_le_mul_of_nonneg_left ht.bounds.1 hh.pos.le
  unfold layer
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh.pos]
  have hm : 0 ≤ h*‖U‖ := mul_nonneg hh.pos.le hp.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc hm) he (norm_nonneg _)
    (mul_nonneg hm (by norm_num))).trans ?_
  change h*‖U‖*(21/20)*(106*‖U⁻¹‖^2) ≤ 128
  rw [norm_inv]
  field_simp
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hp 2))]
  linarith only [mul_le_mul_of_nonneg_right ht' hp.le,sq_nonneg ‖U‖]

end
end VortexM2.FarQuad
