import VortexM2.SapZero

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

def weighted (h : ℝ) (n : ℕ) (P : ℝ → ℝ) (s : ℝ) :=
  h*(h/s)^n*P (time s)

def rate (h : ℝ) (n : ℕ) (P D : ℝ → ℝ) (s : ℝ) :=
  -((h/s)^(n+1)*(D (time s)+n*P (time s)))

theorem power_deriv (h : ℝ) (hs : 0 < s) (n : ℕ) :
    HasDerivAt (fun y => h*(h/y)^n) (-((n:ℝ)*(h/s)^(n+1))) s := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,neg_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have hh := ih.mul ((hasDerivAt_id' s).inv hs.ne' |>.const_mul h)
    simp only [← div_eq_mul_inv] at hh
    simp only [pow_succ _ (n:ℕ),← mul_assoc]
    convert hh using 1
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
    ring

theorem weighted_deriv {D : ℝ → ℝ} (h : ℝ) (n : ℕ) (hs : 0 < s)
    (hp : HasDerivAt P (D (time s)) (time s)) :
    HasDerivAt (weighted h n P) (rate h n P D s) s := by
  have he := (power_deriv h hs n).mul (hp.comp s (time_deriv hs))
  unfold rate weighted
  convert he using 1
  simp only [Function.comp_apply,pow_succ]
  field_simp
  ring

theorem rate_error {D : ℝ → ℝ} (hh : 0 < h) (hs : h ≤ s)
    (he : |modes m F s s (n+1)-(D (time s)+n*P (time s))| ≤ e) :
    |modes m F h s (n+1)+rate h n P D s| ≤ e*h*s⁻¹ := by
  have hl := hh.trans_le hs
  rw [Relay.scale_modes hl h,rate,← sub_eq_add_neg,← mul_sub,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (h/s)^(n+1))]
  have hv : (h/s)^(n+1) ≤ h/s := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one hl).mpr hs))
  exact (mul_le_mul hv he (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end VortexM2.Sap
