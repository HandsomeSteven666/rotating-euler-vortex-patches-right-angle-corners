import VortexM2.HollyBand

open Filter Set
namespace VortexM2.Holly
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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Ilex (number number_ok add add_ok)
variable {v₀ v₁ v₂ : Field}

def testMul (u v w : Pair) :=
  bounded (sub (u.times v) (mul w (2^121))) 305 (2^138)

theorem mul_bound {q₃ : Pair} {h₁ : ℝ → ℂ}
    (hu : Represents q₁ (2^121) f) (hv : Represents q₂ (2^121) g)
    (hw : Represents q₃ (2^121) h₁)
    (hc : testMul q₁ q₂ q₃ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f y*g y-h₁ y‖ ≤ 1/2^94 := by
  have ht := mul_ok hw (2^121)
  rw [Int.cast_pow,Int.cast_ofNat] at ht
  have he := Petal.packed (sub_ok (hu.times hv) ht) (by positivity) hc hy
  push_cast at he
  linarith only [he]

def plus (v : Field) := add (number (2^121) 0) v.code

theorem plus_ok (v : Field) :
    Represents (plus v) (2^121) (fun y => 1+v.eval y) :=
  add_ok (number_ok (by norm_num) (by norm_num)) (field_ok v)

theorem multiply {P₀ P₁ Q₀ Q₁ : ℂ}
    (ha : Willow.Close P₀ P₁ a b) (hb : Willow.Close Q₀ Q₁ c d)
    (hc : ‖P₁*Q₁-Z‖ ≤ 1/2^94) (hs : ‖Z‖ ≤ h)
    (he : b*c+a*d+1/2^94 ≤ e) (ht : e+h ≤ r) :
    Willow.Close (P₀*Q₀) Z r e := by
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (ha.mul hb).gap hc).trans he)
  exact ⟨(Willow.norm_le_norm_sub_add _ _).trans ((add_le_add hh hs).trans ht),
    by linarith only [ht,hs,(norm_nonneg _).trans hh],hh⟩

end
end VortexM2.Holly
