import VortexM2.PanelTraceFixed

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem graph_step (m : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t ≤ 2*d) :
    ‖1-mfoldPolarPoint m d t‖ ≤ 3*d/m := by
  have hg : ‖1-polarUnit (d/m)‖ ≤ d/m := by
    apply le_of_sq_le_sq _ (div_nonneg hd (Nat.cast_nonneg _))
    rw [chord]
    linarith only [one_sub_cos_le_quad (d/m)]
  have hh : ‖(1:ℂ)-(rad m t:ℂ)‖ ≤ t/m := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))))]
    linarith only [Real.add_one_le_exp (-(t/m))]
  have he := dist_triangle (1:ℂ) (polarUnit (d/m)) (mfoldPolarPoint m d t)
  simp only [dist_eq_norm_sub] at he
  refine he.trans ?_
  rw [show polarUnit (d/m)-mfoldPolarPoint m d t =
      (1-(rad m t:ℂ))*polarUnit (d/m) by rw [sub_mul,one_mul];rfl,
    norm_mul,polarUnit_norm,mul_one]
  refine (add_le_add hg hh).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg _)

theorem log_eighth (h : ‖z‖ ≤ 1/8) (n : ℕ) :
    ‖Complex.log (1+z)-Complex.logTaylor (n+2) z‖ ≤ ‖z‖^2*(1/8:ℝ)^n := by
  have ha : 1/2 ≤ 1-‖z‖ := by linarith only [h]
  have hb := one_div_le_one_div_of_le (by norm_num) ha
  rw [one_div] at hb
  norm_num at hb
  refine (Complex.norm_log_sub_logTaylor_le (n+1) (z:=z) (by linarith only [h])).trans ?_
  rw [div_le_iff₀ (by positivity),show n+1+1 = 2+n by omega,pow_add]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) h n) (sq_nonneg _))
    (by push_cast;linarith only [hb,Nat.cast_nonneg (α:=ℝ) n]) (by positivity) (by positivity)

variable {u : ℂ}

theorem piece_eighth (h : Small u c r) (hc : ‖c‖ = 1) (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1)
    (h8 : ‖ratio u c r‖ ≤ 1/8) (n : ℕ) :
    ‖piece u c r-series n u c r‖ ≤ 3*‖1-u‖^2/‖(r:ℂ)-c‖*(1/8:ℝ)^n := by
  rw [BoundaryLog.remove h n,norm_mul]
  refine (mul_le_mul (coeff h hc hu hr) (log_eighth h8 n) (norm_nonneg _) (by positivity)).trans ?_
  rw [ratio,norm_div,norm_mul,hc,mul_one]
  have hp := norm_pos_iff.mpr h.ne
  exact le_of_eq (by field_simp;ring)

end
end VortexM2.PanelTrace
