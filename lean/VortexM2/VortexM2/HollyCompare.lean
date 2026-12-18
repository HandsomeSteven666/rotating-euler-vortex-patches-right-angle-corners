import VortexM2.HollyLinear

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

open Calyx (scan bit value)
variable {l₀ c₀ r₀ : ℤ} {P₀ : Poly} {e₀ : ℕ}

def delta (a b : ℤ) (p q : Poly) (e : ℕ) (l : ℤ) :=
  Block.plus width (transform a b p)
    ((Frond.cheb width 76 q).scale (-l*(bit (1031-e):ℤ)))

def check (a b : ℤ) (p q : Poly) (e : ℕ) (l : ℤ) :=
  decide (p.length ≤ 77) && decide (q.length ≤ 77) && decide (e ≤ 200) &&
    scan width 153 (bit 934) (delta a b p q e l)

set_option exponentiation.threshold 16384

theorem normalize (he : e₀ ≤ 200) (l : ℤ) (u v : ℝ) :
    (scale:ℝ)^76*u+((-l*(bit (1031-e₀):ℤ):ℤ):ℝ)*(2*v) =
      (bit 934:ℝ)*2^98*(u/2^120-l*(v/2^e₀)) := by
  have ha : (scale:ℝ)^76 = (2:ℝ)^912 := by
    rw [scale,Int.cast_pow,Int.cast_ofNat,← pow_mul]
  rw [ha,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Calyx.bit_eq,Calyx.bit_eq,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hk : (2:ℝ)^(1031-e₀) = 2^1031/2^e₀ := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hk,show (934:ℕ) = 912+22 by decide,show (1031:ℕ) = 912+119 by decide,pow_add,pow_add]
  field_simp
  ring

theorem sound (hc : check c₀ r₀ A P₀ e₀ l₀ = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value A 120 (arg c₀ r₀ x)-l₀*value P₀ e₀ x| ≤ 1/2^90 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Calyx.scan_eq] at hc
  have hh : Exact width (delta c₀ r₀ A P₀ e₀ l₀) (fun y =>
      (bit 934:ℝ)*2^98*(value A 120 (arg c₀ r₀ y)-l₀*value P₀ e₀ y)) := by
    apply ((trans_ok c₀ r₀ (A:=A) hc.1.1.1).plus
      ((Frond.exact_cheb width (D:=76) hc.1.1.2).scale (-l₀*(bit (1031-e₀):ℤ)))).congr
    intro y
    exact normalize hc.1.2 l₀ _ _
  have he := hh.bound hc.2 hx
  have ht : (0:ℝ) < bit 934 := by rw [Calyx.bit_eq];positivity
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(bit 934:ℝ)*2^98),
    mul_assoc,mul_comm (↑(153:ℕ):ℝ)] at he
  replace he := le_of_mul_le_mul_left he ht
  push_cast at he
  linarith only [he]

end
end VortexM2.Holly
