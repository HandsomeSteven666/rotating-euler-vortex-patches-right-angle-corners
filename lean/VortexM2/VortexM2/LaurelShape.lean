import VortexM2.HollyControl

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
structure State where
  e : ℂ
  v : ℂ
  u : ℂ
  g : ℂ
  sq : ℂ
  vg : ℂ
  vu : ℂ

def state (E V S : ℂ) : State :=
  let U := E*V
  let G := (1+U)*S
  ⟨E,V,U,G,V*V,V*G,V*U⟩

def leading (q : State) (X Y O T D J : ℂ) :=
  2+q.u-O*T+(X*(3*q.vg-2*I*q.vu)+Y*T*(q.g-2*I*q.u))*D-
    (X*q.sq+Y*T*q.v)*J

def trailing (q : State) (X Y T D H K : ℂ) :=
  2+q.u+(X*q.vg+Y*T*q.g)*D-(H+K+2*I*q.e*H)

def remainder (q : State) (X Y T T₀ D H K : ℂ) :=
  T*trailing q X Y T D H K+(T-T₀)*(H+K+2*I*q.e*H)

def actual (x e g : ℝ) (V : ℂ) := state (e*(x:ℂ)) V ((g:ℂ)+I)

theorem low_first (x e g : ℝ) (V T D J : ℂ) :
    Oak.front 0 x e g ((x:ℂ)*V) T D J =
      (x:ℂ)*leading (actual x e g V) x 1 e T D J := by
  simp only [Oak.front,Maple.scale,if_true,Ash.anchor,Ash.ratio,Complex.ofReal_one,
    leading,actual,state]
  ring

theorem low_second (x e g : ℝ) (V T T₀ D H K : ℂ) :
    Oak.back 0 x e g ((x:ℂ)*V) T D (Hazel.adjust x T₀ H) (Hazel.adjust x T₀ (H+K)) =
      -(x:ℂ)*remainder (actual x e g V) x 1 T T₀ D H K := by
  simp only [Oak.back,Hazel.adjust,Maple.scale,if_true,Ash.anchor,Ash.ratio,
    Complex.ofReal_one,remainder,trailing,actual,state]
  ring

theorem high_first (hx : 0 < x) (e g : ℝ) (V T D J : ℂ) :
    Oak.front 0 x e g ((x:ℂ)*V) T (D/x) ((J-D)/x) =
      (x:ℂ)*leading (actual x e g V) 1 (↑(x⁻¹:ℝ)) e T D (J-D) := by
  rw [Rowan.main_eq hx]
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Rowan.mainAt,leading,actual,state,Complex.ofReal_inv]
  field_simp
  ring

theorem high_second (hx : 0 < x) (e g : ℝ) (V T T₀ D H K : ℂ) :
    Oak.back 0 x e g ((x:ℂ)*V) T (D/x) (Hazel.adjust x T₀ H) (Hazel.adjust x T₀ (H+K)) =
      -(x:ℂ)*remainder (actual x e g V) 1 (↑(x⁻¹:ℝ)) T T₀ D H K := by
  rw [Rowan.lower_eq hx]
  simp only [Rowan.lowerAt,remainder,trailing,actual,state]
  ring

end
end VortexM2.Laurel
