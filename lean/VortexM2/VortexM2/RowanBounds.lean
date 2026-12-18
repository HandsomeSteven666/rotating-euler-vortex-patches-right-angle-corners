import VortexM2.RowanAlgebra

open Filter Set
namespace VortexM2.Rowan
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
variable {V₀ T₀ G₀ D H dD dH : ℂ} {g₀ : ℝ}

theorem front (hi : Inputs e x V T ((g₀:ℂ)+I) Y V₀ T₀ G₀)
    (hd : ‖D‖ ≤ 4) (ht : ‖dD‖ ≤ 16)
    (hh : ‖normalized Y V₀ T₀ G₀ D dD‖ ≤ 1/2^68) :
    ‖Oak.front 0 x e g₀ ((x:ℂ)*V) T (D/x) ((dD-D)/x)‖ ≤ 1/2^59 := by
  have h1 := same (by simp : ‖(1:ℂ)‖ ≤ 1)
  have h2 := same (by norm_num : ‖(2:ℂ)‖ ≤ 2)
  have hA := hi.vector.add (hi.decay.mul hi.offset)
  have hR := h1.add (hi.angle.mul hi.vector)
  have hL := (hR.mul hi.slope).mul (same hd)
  have hK := (h2.mul hR).sub (hi.angle.mul hA)
  have hJ := ((same ht).sub (same hd)).add
    (((h2.mul (same Complex.norm_I.le)).mul hi.angle).mul (same hd))
  have hP := (hK.add (((h2.mul hi.vector).add hA).mul hL)).sub
    (hA.mul (hi.vector.mul hJ))
  simp only [zero_mul,mul_zero,add_zero,sub_zero,one_mul,mul_one] at hP
  have h := (same hi.high).mul hP
  have hz : ‖(x:ℂ)*normalized Y V₀ T₀ G₀ D dD‖ ≤ 96*(1/2^68) := by
    rw [norm_mul]
    exact mul_le_mul hi.high hh (norm_nonneg _) (by norm_num)
  rw [main_eq hi.pos]
  exact h.pass hz (by norm_num)

theorem back (hi : Inputs e x V T ((g₀:ℂ)+I) Y V₀ T₀ G₀)
    (hd : ‖D‖ ≤ 4) (hc : ‖H‖ ≤ 4)
    (hh : ‖smooth Y V₀ T₀ G₀ D H dH‖ ≤ 1/2^68) :
    ‖Oak.back 0 x e g₀ ((x:ℂ)*V) T (D/x) (Hazel.adjust x T₀ H)
      (Hazel.adjust x T₀ (H+dH))‖ ≤ 1/2^52 := by
  have h1 := same (by simp : ‖(1:ℂ)‖ ≤ 1)
  have h2 := same (by norm_num : ‖(2:ℂ)‖ ≤ 2)
  have hA := hi.vector.add (hi.decay.mul hi.offset)
  have hR := h1.add (hi.angle.mul hi.vector)
  have hL := (hR.mul hi.slope).mul (same hd)
  have hJ := (same (le_refl ‖H+dH‖)).add
    (((h2.mul (same Complex.norm_I.le)).mul hi.angle).mul (same hc))
  have hP := (hi.offset.mul ((hR.add h1).add (hA.mul hL))).sub
    ((same hi.offset.approx).mul hJ)
  simp only [zero_mul,mul_zero,add_zero,one_mul,mul_one,one_add_one_eq_two] at hP
  have h := (same hi.high).neg.mul hP
  have hz : ‖(-(x:ℂ))*(T₀*smooth Y V₀ T₀ G₀ D H dH)‖ ≤ 96*(3*(1/2^68)) := by
    rw [norm_mul,norm_neg,norm_mul]
    exact mul_le_mul hi.high (mul_le_mul hi.offset.approx hh (norm_nonneg _)
      (by norm_num)) (by positivity) (by norm_num)
  rw [smooth,mul_sub T₀] at hz
  rw [lower_eq hi.pos]
  exact h.pass hz (by norm_num)

end
end VortexM2.Rowan
