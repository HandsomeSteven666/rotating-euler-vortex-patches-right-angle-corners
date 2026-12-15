import VortexM2.AtlasLog

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem invert (hc : c ∈ Ioc 0 Real.pi) (ha : a ≤ ell c) (hb : b < a)
    (hd : 96*b ≤ (a-b)*a) (he : ‖divisor Z-ell c‖ ≤ b) :
    divisor Z ≠ 0 ∧ ‖complexCenterZ Z-centerZ c‖ ≤ 1/96 := by
  have hp := zero_lt_one.trans_le (ell_low hc)
  have hr : a-b ≤ ‖divisor Z‖ := by
    have ht := norm_sub_le (divisor Z) (divisor Z-ell c)
    rw [sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at ht
    linarith only [ht,he,ha]
  have hm := sub_pos.mpr hb
  have hn := norm_pos_iff.mp (hm.trans_le hr)
  have hh : (ell c:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h0 := (norm_nonneg _).trans he
  have hf := mul_le_mul hr ha (h0.trans hb.le) (norm_nonneg _)
  refine ⟨hn,?_⟩
  change ‖(divisor Z)⁻¹ - (centerZ c:ℂ)‖ ≤ _
  rw [z_eq hc,Complex.ofReal_inv,
    show (divisor Z)⁻¹-(ell c:ℂ)⁻¹ = (ell c-divisor Z)/(divisor Z*ell c) by field_simp,
    norm_div,norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_le_iff₀ (mul_pos (hm.trans_le hr) hp)]
  linarith only [hd,hf,he]

theorem Region.control (h : Region c Z) :
    complexCenterArg Z ∈ Complex.slitPlane ∧ divisor Z ≠ 0 ∧
      ‖complexCenterZ Z-centerZ c‖ ≤ 1/96 := by
  rcases h.wide with hl|hl
  · obtain ⟨hh,he⟩ := log_close h.phase (r:=1/16) (by constructor <;> norm_num)
      (by rw [one_div,inv_mul_eq_div];exact h.close)
    exact ⟨hh,invert h.phase (ell_three h.phase hl) (by norm_num) (by norm_num) he⟩
  obtain ⟨hh,he⟩ := log_close h.phase (r:=1/128) (by constructor <;> norm_num)
    (by rw [one_div,inv_mul_eq_div];exact hl)
  exact ⟨hh,invert h.phase (ell_low h.phase) (by norm_num) (by norm_num) he⟩

end
end VortexM2.Atlas
