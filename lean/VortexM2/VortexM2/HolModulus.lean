import VortexM2.HolAtan

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

theorem ratio_le (hx : wedge X) : ‖top X‖ ≤ 3*‖bot X‖ := by
  have he : ‖top X‖^2 ≤ 9*‖bot X‖^2 := by
    rw [wedge,pow_two,Complex.mul_re] at hx
    simp only [Complex.sq_norm,Complex.normSq_apply,top,bot,Complex.add_re,
      Complex.sub_re,Complex.sub_im,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    nlinarith only [hx,sq_nonneg (8*X.im+5)]
  nlinarith only [he,norm_nonneg (bot X)]

theorem log_bound (X : ℂ) (h : |Real.log ‖X‖| ≤ b) : ‖Complex.log X‖ ≤ b + 4 := by
  have he := Complex.norm_le_abs_re_add_abs_im (Complex.log X)
  rw [Complex.log_re,Complex.log_im] at he
  exact he.trans (add_le_add h ((Complex.abs_arg_le_pi X).trans Real.pi_lt_four.le))

theorem atan_le (hx : wedge X) : ‖Complex.arctan X‖ ≤ 3 := by
  have ht := norm_pos_iff.mpr (nonzero hx).1
  have hb := norm_pos_iff.mpr (nonzero hx).2
  have hy : wedge (-X) := by simpa only [wedge,neg_sq] using hx
  have hd : ‖bot X‖ ≤ 3*‖top X‖ := by
    simpa only [top,bot,neg_mul,sub_neg_eq_add,← sub_eq_add_neg] using ratio_le hy
  have hu : ‖top X / bot X‖ ≤ 3 := by
    rw [norm_div,div_le_iff₀ hb]
    exact ratio_le hx
  have hl : (3:ℝ)⁻¹ ≤ ‖top X / bot X‖ := by
    rw [norm_div,le_div_iff₀ hb]
    linarith only [hd]
  have hg := Real.log_le_log (by norm_num) hl
  rw [Real.log_inv] at hg
  have hh := Real.log_le_log ((by norm_num : (0:ℝ)<3⁻¹).trans_le hl) hu
  have he := log_bound (top X / bot X) (b:=2) (by
    rw [abs_le]
    constructor <;> linarith only [hg,hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])
  rw [Complex.arctan,norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  unfold top bot at he
  linarith only [he]

end
end VortexM2.Hol
