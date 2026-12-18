import VortexM2.OakWeight

open Filter Set
namespace VortexM2.Oak
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def retime (w : Witness) : Witness := ⟨w.p ∘ Real.log,w.q ∘ Real.log⟩

def packet (w : Packet) : Packet := fun k p => retime (w k p)

theorem pullback {f : ℝ → ℂ} (hx : 0 < x) (hf : HasDerivAt f V (Real.log x)) :
    HasDerivAt (f ∘ Real.log) (V/(x:ℂ)) x := by
  convert hf.scomp x (Real.hasDerivAt_log hx.ne') using 1
  rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

def front (k : ℕ) (x e g : ℝ) (B T D dD : ℂ) :=
  let A := B+(Maple.scale k e:ℂ)*T
  let R := Ash.anchor k e B
  let L := (Maple.scale k e:ℂ)*R*((g:ℂ)+I)*D
  (x:ℂ)*(2*R-(Ash.ratio k e:ℂ)*A+(2*B+A)*L)-
    A*B*(dD+2*I*(e:ℂ)*x*D)

def back (k : ℕ) (x e g : ℝ) (B T D C dC : ℂ) :=
  let A := B+(Maple.scale k e:ℂ)*T
  let R := Ash.anchor k e B
  let L := (Maple.scale k e:ℂ)*R*((g:ℂ)+I)*D
  (-(x:ℂ))*T*(R+1+A*L)-(dC+2*I*(e:ℂ)*x*C)

theorem front_eq (hx : 0 < x) (k : ℕ) (e g : ℝ) (B T D dD : ℂ) :
    front k x e g B T D dD = (x:ℂ)*Ash.leading k e g B T D (dD/(x:ℂ)) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [front,Ash.leading,Ash.rate]
  field_simp [hn]
  ring

theorem back_eq (hx : 0 < x) (k : ℕ) (e g : ℝ) (B T D C dC : ℂ) :
    back k x e g B T D C dC = (x:ℂ)*Ash.trailing k e g B T D C (dC/(x:ℂ)) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [back,Ash.trailing,Ash.rate]
  field_simp [hn]
  ring

def Check (w : Witness) (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) (ε δ : ℝ) :=
  let τ := Real.log x
  let e := d/m
  let g := Maple.slope (Sepal.source m) (d*x)
  let B := Ash.major m k F d x
  let T := Ash.shift m F d p
  ∃ dD dC, HasDerivAt w.p dD τ ∧ HasDerivAt w.q dC τ ∧
    ‖front k x e g B T (w.p τ) dD‖ ≤ ε ∧ ‖back k x e g B T (w.p τ) (w.q τ) dC‖ ≤ δ

theorem sound {w : Witness} {p : Bool} {ε δ : ℝ} (hx : 0 < x)
    (h : Check w m k F d x p ε δ) :
    Ash.Check (retime w) m k (Sepal.source m) F d x p (ε/x) (δ/x) := by
  obtain ⟨dD,dC,hD,hC,hf,hg⟩ := h
  rw [front_eq hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,mul_comm] at hf
  rw [back_eq hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,mul_comm] at hg
  exact ⟨_,_,pullback hx hD,pullback hx hC,(le_div_iff₀ hx).mpr hf,(le_div_iff₀ hx).mpr hg⟩

end
end VortexM2.Oak
