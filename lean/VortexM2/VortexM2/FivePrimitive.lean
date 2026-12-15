import VortexM2.FiveRise
import VortexM2.WallPoly

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

theorem from_poly {P R f : ℝ → ℝ} (hf : Continuous f) (hR : Continuous R)
    (hp : ∀ y, HasDerivAt (fun x => -weight 5 x * P (rho x)) (weight 5 y * R (rho y)) y)
    (h : ∀ y, 0 ≤ y → R (rho y) ≤ f y) (hl : 0 ≤ l) (hu : l ≤ u) :
    weight 5 l * P (rho l) - weight 5 u * P (rho u) ≤ mass l u f := by
  have i := mass_int (f := fun y => R (rho y))
    (hR.comp (show Continuous rho by unfold rho;fun_prop)) l u
  have he := intervalIntegral.integral_mono_on hu i (mass_int hf l u) (fun y hy =>
    mul_le_mul_of_nonneg_left (h y (hl.trans hy.1)) (Vertical.wpos _ _).le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hp y) i] at he
  apply le_trans _ he
  exact le_of_eq (by ring)

theorem d_rho (y : ℝ) : HasDerivAt rho (-rho y) y := by
  convert (hasDerivAt_id' y).neg.exp using 1
  unfold rho;ring

theorem d_poly {P : ℝ → ℝ} (h : HasDerivAt P a (rho y))
    (he : 2/5*P (rho y)+rho y*a = b) :
    HasDerivAt (fun x => -weight 5 x*P (rho x)) (weight 5 y*b) y := by
  convert (dw 5 y).neg.mul (h.comp y (d_rho y)) using 1
  rw [← he,Function.comp_apply]
  push_cast
  ring

end
end VortexM2.Five
