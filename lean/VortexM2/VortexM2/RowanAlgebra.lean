import VortexM2.RowanInputs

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
variable {V₀ T₀ G₀ D H dD dH : ℂ} {r₀ : ℝ}

def normalized (Y V T G D dD : ℂ) :=
  let A := V+Y*T
  2+(2*V+A)*(G*D)-A*(V*(dD-D))

def smooth (Y V T G D H dH : ℂ) :=
  2+(V+Y*T)*(G*D)-(H+dH)

def mainAt (x e g : ℝ) (V T D dD : ℂ) :=
  let A := V+((↑(x⁻¹:ℝ)):ℂ)*T
  let E := (e:ℂ)*x
  let R := 1+E*V
  let L := R*((g:ℂ)+I)*D
  (x:ℂ)*(2*R-E*A+(2*V+A)*L-A*(V*(dD-D+2*I*E*D)))

def lowerAt (x e g : ℝ) (V T T₀ D H dH : ℂ) :=
  let A := V+((↑(x⁻¹:ℝ)):ℂ)*T
  let E := (e:ℂ)*x
  let R := 1+E*V
  let L := R*((g:ℂ)+I)*D
  (-(x:ℂ))*(T*(R+1+A*L)-T₀*(H+dH+2*I*E*H))

theorem main_eq (hx : 0 < x) (e g : ℝ) (V T D dD : ℂ) :
    Oak.front 0 x e g ((x:ℂ)*V) T (D/x) ((dD-D)/x) = mainAt x e g V T D dD := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Oak.front,Maple.scale,Ash.anchor,Ash.ratio,if_true,Complex.ofReal_one,one_mul,
    mainAt,Complex.ofReal_inv]
  field_simp [hn]
  ring

theorem lower_eq (hx : 0 < x) (e g : ℝ) (V T T₀ D H dH : ℂ) :
    Oak.back 0 x e g ((x:ℂ)*V) T (D/x) (Hazel.adjust x T₀ H)
      (Hazel.adjust x T₀ (H+dH)) = lowerAt x e g V T T₀ D H dH := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Oak.back,Maple.scale,Ash.anchor,Ash.ratio,if_true,Complex.ofReal_one,one_mul,
    lowerAt,Hazel.adjust,Complex.ofReal_inv]
  field_simp [hn]
  ring

end
end VortexM2.Rowan
