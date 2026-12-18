import VortexM2.WillowInputs

open Filter Set
namespace VortexM2.Willow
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

variable {V₀ T₀ G₀ D C dD dC : ℂ} {g : ℝ}

/-- The residual after division by exp τ, with the small angle set to zero. -/
def first (X V T G D dD : ℂ) :=
  let B := X*V
  let A := B+T
  (2+(2*B+A)*(G*D))-A*V*dD

def second (X V T G D dC : ℂ) :=
  let B := X*V
  (-X)*T*(2+(B+T)*(G*D))-dC

theorem front (hi : Inputs e x V T ((g:ℂ)+I) X V₀ T₀ G₀)
    (hd : ‖D‖ ≤ 4) (ht : ‖dD‖ ≤ 16)
    (hh : ‖first X V₀ T₀ G₀ D dD‖ ≤ 1/2^62) :
    ‖Oak.front 0 x e g ((x:ℂ)*V) T D dD‖ ≤ 1/2^59 := by
  have h1 := same (by simp : ‖(1:ℂ)‖ ≤ 1)
  have h2 := same (by norm_num : ‖(2:ℂ)‖ ≤ 2)
  have hB := hi.step.mul hi.vector
  have hA := hB.add hi.offset
  have hR := h1.add (hi.angle.mul hB)
  have hL := (hR.mul hi.slope).mul (same hd)
  have hK := (h2.mul hR).sub (hi.angle.mul hA)
  have hJ := (same ht).add ((((h2.mul (same Complex.norm_I.le)).mul hi.angle).mul hi.step).mul
    (same hd))
  have hP := (hK.add (((h2.mul hB).add hA).mul hL)).sub ((hA.mul hi.vector).mul hJ)
  simp only [zero_mul,mul_zero,add_zero,sub_zero,one_mul,mul_one] at hP
  have h := (same hi.step.exact).mul hP
  have hz : ‖(x:ℂ)*first X V₀ T₀ G₀ D dD‖ ≤ 3*(1/2^62) := by
    rw [norm_mul]
    exact mul_le_mul hi.step.exact hh (norm_nonneg _) (by norm_num)
  have hf := h.pass hz (show _ ≤ (1:ℝ)/2^59 by norm_num)
  simp only [Oak.front,Maple.scale,Ash.anchor,Ash.ratio,if_true,Complex.ofReal_one,one_mul]
  convert hf using 2
  ring

theorem back (hi : Inputs e x V T ((g:ℂ)+I) X V₀ T₀ G₀)
    (hd : ‖D‖ ≤ 4) (hc : ‖C‖ ≤ 64)
    (hh : ‖second X V₀ T₀ G₀ D dC‖ ≤ 1/2^53) :
    ‖Oak.back 0 x e g ((x:ℂ)*V) T D C dC‖ ≤ 1/2^52 := by
  have h1 := same (by simp : ‖(1:ℂ)‖ ≤ 1)
  have h2 := same (by norm_num : ‖(2:ℂ)‖ ≤ 2)
  have hB := hi.step.mul hi.vector
  have hA := hB.add hi.offset
  have hR := h1.add (hi.angle.mul hB)
  have hL := (hR.mul hi.slope).mul (same hd)
  have hJ := (same (le_refl ‖dC‖)).add
    ((((h2.mul (same Complex.norm_I.le)).mul hi.angle).mul hi.step).mul (same hc))
  have h := ((hi.step.neg.mul hi.offset).mul ((hR.add h1).add (hA.mul hL))).sub hJ
  simp only [zero_mul,mul_zero,add_zero,one_mul,mul_one,one_add_one_eq_two] at h
  simp only [Oak.back,Maple.scale,Ash.anchor,Ash.ratio,if_true,Complex.ofReal_one,one_mul]
  exact h.pass hh (by norm_num)

end
end VortexM2.Willow
