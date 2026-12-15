import VortexM2.ContactArcCrest

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem narrow_shape (hy : 0 < y) (hz : z ∈ Icc 0 y)
    (hl : 82/100*y ≤ r) (hu : r ≤ 13/10*y) :
    (29835/10000*y^2-1266/1000*z^2)*(r^2+z^2) ≤ 3987/1000*r*y^3 := by
  let R := 13/10*y
  let A := 29835/10000*y^2-1266/1000*z^2
  have hz' := pow_le_pow_left₀ hz.1 hz.2 2
  have hn : 0 ≤ A := by unfold A; linarith only [hz',sq_nonneg y]
  have h : R*(r^2+z^2) ≤ r*(R^2+z^2) := by
    have hh : z^2 ≤ r*R := by
      unfold R
      linarith only [hz',mul_le_mul_of_nonneg_right hl hy.le,sq_nonneg y]
    linarith only [mul_nonneg (sub_nonneg.mpr (show r ≤ R from hu)) (sub_nonneg.mpr hh)]
  have he : A*(R^2+z^2) ≤ 3987/1000*R*y^3 := by
    unfold A R
    linarith only [sq_nonneg (z^2-1/3*y^2),sq_nonneg (y*z),sq_nonneg (y^2)]
  have hr : 0 ≤ r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < R from mul_pos (by norm_num) hy)
  change R*(A*(r^2+z^2)) ≤ _
  calc
    _ = A*(R*(r^2+z^2)) := by ring
    _ ≤ A*(r*(R^2+z^2)) := mul_le_mul_of_nonneg_left h hn
    _ = r*(A*(R^2+z^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hr).trans_eq (by ring)

theorem wide_shape (hy : 0 < y) (hz : z ∈ Icc 0 y)
    (hl : 82/100*y ≤ r) (hu : r ≤ 34/25*y) :
    (28632/10000*y^2-11379/10000*z^2)*(r^2+z^2) ≤ 3987/1000*r*y^3 := by
  let R := 34/25*y
  let A := 28632/10000*y^2-11379/10000*z^2
  have hz' := pow_le_pow_left₀ hz.1 hz.2 2
  have hn : 0 ≤ A := by unfold A; linarith only [hz',sq_nonneg y]
  have h : R*(r^2+z^2) ≤ r*(R^2+z^2) := by
    have hh : z^2 ≤ r*R := by
      unfold R
      linarith only [hz',mul_le_mul_of_nonneg_right hl hy.le,sq_nonneg y]
    linarith only [mul_nonneg (sub_nonneg.mpr (show r ≤ R from hu)) (sub_nonneg.mpr hh)]
  have he : A*(R^2+z^2) ≤ 3987/1000*R*y^3 := by
    unfold A R
    linarith only [sq_nonneg (z^2-1/3*y^2),sq_nonneg (y*z),sq_nonneg (y^2)]
  have hr : 0 ≤ r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < R from mul_pos (by norm_num) hy)
  change R*(A*(r^2+z^2)) ≤ _
  calc
    _ = A*(R*(r^2+z^2)) := by ring
    _ ≤ A*(r*(R^2+z^2)) := mul_le_mul_of_nonneg_left h hn
    _ = r*(A*(R^2+z^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hr).trans_eq (by ring)

end
end VortexM2.ContactArc
