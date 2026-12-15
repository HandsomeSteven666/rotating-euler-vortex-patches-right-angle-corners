import VortexM2.AtlasControl
import VortexM2.ComplexProfileExtension

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

structure Region (c : ℝ) (Z : ℂ) : Prop where
  phase : c ∈ Ioc 0 Real.pi
  close : ‖Z-c‖ ≤ c/16
  wide : c ≤ 1/8 ∨ ‖Z-c‖ ≤ c/128

theorem base_bounds (hc : c ∈ Ioc 0 Real.pi) : 0 < centerA c ∧ centerA c ≤ c := by
  have hf := fac_bounds hc
  change 0 < c * fac c ∧ c * fac c ≤ c
  exact ⟨mul_pos hc.1 (by linarith only [hf.1]),mul_le_of_le_one_right hc.1.le hf.2⟩

theorem arg_pos (hc : c ∈ Ioc 0 Real.pi) : 0 < centerArg c :=
  div_pos (mul_pos two_pos (base_bounds hc).1) Real.pi_pos

theorem a_bound (hc : c ∈ Ioc 0 Real.pi) (hz : ‖Z-c‖ ≤ c) :
    ‖complexCenterA Z - centerA c‖ ≤ ‖Z-c‖*fac c := by
  have he : complexCenterA Z - centerA c =
      (Z-c)*(Complex.ofReal (1-c/Real.pi) - (Z-c)/(2*(Real.pi:ℂ))) := by
    rw [← complexCenterA_real,complexCenterA,complexCenterA]
    push_cast
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
    ring
  rw [he,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  have hf : 0 ≤ 1-c/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hc.2)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,norm_div,norm_mul,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,fac]
  have hm := div_le_div_of_nonneg_right hz (by positivity : 0 ≤ 2*Real.pi)
  refine (add_le_add le_rfl hm).trans_eq ?_
  ring

theorem rel (hc : c ∈ Ioc 0 Real.pi) (hr : r ≤ 1) (hz : ‖Z-c‖ ≤ r*c) :
    ‖complexCenterArg Z - centerArg c‖ ≤ r*centerArg c := by
  have ha := (a_bound hc (hz.trans (mul_le_of_le_one_left hc.1.le hr))).trans
    (mul_le_mul_of_nonneg_right hz (by linarith only [(fac_bounds hc).1] : 0 ≤ fac c))
  rw [← complexCenterArg_real,complexCenterArg,complexCenterArg,
    complexCenterA_real,← sub_div,← mul_sub,norm_div,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha two_pos.le)
    Real.pi_pos.le).trans_eq ?_
  change _ = r*(2*(c*fac c)/Real.pi)
  ring

end
end VortexM2.Atlas
