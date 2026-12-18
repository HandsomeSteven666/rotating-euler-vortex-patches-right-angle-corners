import VortexM2.RowanIntegral

open Filter Set
namespace VortexM2.Juniper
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

open Calyx (width arg scan bit value)
variable {l₀ c₀ r₀ : ℤ} {P₀ : Poly} {e₀ : ℕ}

def delta (a b : ℤ) (p q : Poly) (e : ℕ) (l : ℤ) :=
  Block.plus width (Calyx.transform a b p)
    ((Frond.cheb width 76 q).scale (-l*(bit (8707-e):ℤ)))

def check (a b : ℤ) (p q : Poly) (e : ℕ) (l : ℤ) :=
  decide (p.length ≤ 77) && decide (q.length ≤ 77) && decide (e ≤ 200) &&
    scan width 153 (bit 8623) (delta a b p q e l)

set_option exponentiation.threshold 16384

theorem normalize (he : e₀ ≤ 200) (l : ℤ) (u v : ℝ) :
    (Calyx.scale:ℝ)^76*u+((-l*(bit (8707-e₀):ℤ):ℤ):ℝ)*(2*v) =
      (bit 8623:ℝ)*2^85*(u/2^120-l*(v/2^e₀)) := by
  have ha : (Calyx.scale:ℝ)^76 = (2:ℝ)^8588 := by
    rw [Calyx.scale,Int.cast_pow,Int.cast_ofNat,← pow_mul]
  rw [ha,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Calyx.bit_eq,Calyx.bit_eq,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hk : (2:ℝ)^(8707-e₀) = 2^8707/2^e₀ := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hk,show (8623:ℕ) = 8588+35 by decide,show (8707:ℕ) = 8588+119 by decide,pow_add,pow_add]
  field_simp
  ring

theorem sound (hc : check c₀ r₀ A P₀ e₀ l₀ = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value A 120 (arg c₀ r₀ x)-l₀*value P₀ e₀ x| ≤ 1/2^77 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Calyx.scan_eq] at hc
  have hh : Exact width (delta c₀ r₀ A P₀ e₀ l₀) (fun y =>
      (bit 8623:ℝ)*2^85*(value A 120 (arg c₀ r₀ y)-l₀*value P₀ e₀ y)) := by
    apply ((Calyx.trans_ok c₀ r₀ (A:=A) hc.1.1.1).plus
      ((Frond.exact_cheb width (D:=76) hc.1.1.2).scale (-l₀*(bit (8707-e₀):ℤ)))).congr
    intro y
    exact normalize hc.1.2 l₀ _ _
  have he := hh.bound hc.2 hx
  have ht : (0:ℝ) < bit 8623 := by rw [Calyx.bit_eq];positivity
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(bit 8623:ℝ)*2^85),
    mul_assoc,mul_comm (↑(153:ℕ):ℝ)] at he
  replace he := le_of_mul_le_mul_left he ht
  push_cast at he
  linarith only [he]

end
end VortexM2.Juniper
