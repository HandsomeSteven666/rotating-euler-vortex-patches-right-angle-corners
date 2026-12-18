import VortexM2.IlexDelta

open Filter Set
namespace VortexM2.Ilex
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

def form (A V D L T H : ℂ) := A*A*V*D*L-T*H
def formula (A V D L T H : Pair) :=
  sub ((((A.times A).times V).times D).times L) (mul (T.times H) (2^309))

theorem formula_ok {A₀ V₀ D₀ L₀ T₀ H₀ : Pair} {a₁ v₁ d₁ l₁ t₁ h₁ : ℝ → ℂ}
    (ha : Represents A₀ (2^103) a₁) (hv : Represents V₀ (2^103) v₁)
    (hd : Represents D₀ (2^103) d₁) (hl : Represents L₀ (2^103) l₁)
    (ht : Represents T₀ (2^103) t₁) (hh : Represents H₀ (2^103) h₁) :
    Represents (formula A₀ V₀ D₀ L₀ T₀ H₀) (2^515)
      (fun y => form (a₁ y) (v₁ y) (d₁ y) (l₁ y) (t₁ y) (h₁ y)) := by
  have h := (((ha.times ha).times hv).times hd).times hl
  have u := mul_ok (ht.times hh) (2^309)
  rw [show (2:ℝ)^103*2^103*2^103*2^103*2^103 = 2^515 by norm_num] at h
  rw [show (↑((2:ℤ)^309):ℝ)*(2^103*2^103) = 2^515 by norm_num] at u
  exact sub_ok h u

def hi (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := (Sage.data m p).top
  let V := Yew.high m y
  let T := Yew.turn m p y
  form (96*V+T) V (v.d.val y) (view (endp m p) y) (96*T) (v.h.val y)

def hiCode (m : ℕ) (p : Bool) :=
  let v := (Sage.data m p).top
  let T := turn m p
  formula (add (upper m) T) (slope (Yew.top m)) (pair v.d)
    (first (endp m p)) (mul T 96) (pair v.h)

theorem hi_ok (m : ℕ) (p : Bool) : Represents (hiCode m p) (2^515) (hi m p) := by
  have ht := int_ok (turn_ok m p) 96
  rw [Int.cast_ofNat] at ht
  exact formula_ok (add_ok (upper_ok m) (turn_ok m p)) (slope_ok (Yew.top m))
    (pair_ok _) (first_ok _) ht (pair_ok _)

def lo (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Sage.data m p
  let V := Yew.low m y
  let T := Yew.turn m p y
  form (V+2*T) V (v.left.d.val y-v.right.d.val y) (delta m p y)
    (4*T) (v.left.h.val y-4*v.right.h.val y)

def loCode (m : ℕ) (p : Bool) :=
  let v := Sage.data m p
  let V := slope (Yew.half m)
  let T := turn m p
  formula (add V (mul T 2)) V (sub (pair v.left.d) (pair v.right.d))
    (deltaCode m p) (mul T 4) (sub (pair v.left.h) (mul (pair v.right.h) 4))

theorem lo_ok (m : ℕ) (p : Bool) : Represents (loCode m p) (2^515) (lo m p) := by
  have ht := int_ok (turn_ok m p) 2
  have hu := int_ok (turn_ok m p) 4
  have hv := int_ok (pair_ok (Sage.data m p).right.h) 4
  rw [Int.cast_ofNat] at ht hu hv
  exact formula_ok (add_ok (slope_ok (Yew.half m)) ht) (slope_ok (Yew.half m))
    (sub_ok (pair_ok _) (pair_ok _)) (deltaCode_ok m p) hu (sub_ok (pair_ok _) hv)

end
end VortexM2.Ilex
