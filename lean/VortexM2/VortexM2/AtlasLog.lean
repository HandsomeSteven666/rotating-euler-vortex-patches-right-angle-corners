import VortexM2.AtlasArgument

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

def divisor (Z : ℂ) := 1-Complex.log (complexCenterArg Z)

theorem ell_low (hc : c ∈ Ioc 0 Real.pi) : 1 ≤ ell c := by
  have hi : centerArg c ≤ 1 := sub_nonneg.mp (by rw [centerArg_comp_square];positivity)
  unfold ell
  linarith only [Real.log_nonpos (arg_pos hc).le hi]

theorem ell_three (hc : c ∈ Ioc 0 Real.pi) (hd : c ≤ 1/8) : 3 ≤ ell c := by
  have hu : centerArg c ≤ ((2:ℝ)^3)⁻¹ := by
    rw [centerArg,div_le_iff₀ Real.pi_pos]
    linarith only [(base_bounds hc).2,hd,Real.pi_gt_three]
  have hi := Real.log_le_log (arg_pos hc) hu
  rw [Real.log_inv,Real.log_pow] at hi
  push_cast at hi
  unfold ell
  linarith only [hi,Real.log_two_gt_d9]

theorem log_close (hc : c ∈ Ioc 0 Real.pi) (hr : r ∈ Ico (0:ℝ) 1)
    (hz : ‖Z-c‖ ≤ r*c) :
    complexCenterArg Z ∈ Complex.slitPlane ∧ ‖divisor Z-ell c‖ ≤ r/(1-r) := by
  have hp := arg_pos hc
  have he := rel hc hr.2.le hz
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at ht
  have hs : (1-r)*centerArg c ≤ (complexCenterArg Z).re := by linarith only [ht.1]
  have hm := sub_pos.mpr hr.2
  have hb := mul_pos hm hp
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (hb.trans_le hs)),?_⟩
  have hh : (1-r)*centerArg c ≤ (centerArg c:ℂ).re := by
    rw [Complex.ofReal_re]
    linarith only [mul_nonneg hr.1 hp.le]
  have hg := complexLog_lipschitz_halfPlane hb hh hs
  rw [divisor,ell,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_log hp.le,
    sub_sub_sub_cancel_left,norm_sub_rev]
  exact hg.trans ((mul_le_mul_of_nonneg_left he (inv_pos.mpr hb).le).trans_eq
    (by field_simp;ring))

end
end VortexM2.Atlas
