import VortexM2.AcerWindow

open Filter Set
namespace VortexM2.Cassis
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
open Holly (arg width scale transform trans_ok)
open Petal (entries)
variable {l₀ c₀ r₀ a₀ b₀ : ℤ} {P₀ : Poly}


def residual (a b c d : ℤ) (p q : Poly) (l : ℤ) :=
  Block.plus width ((transform a b p).scale l) ((transform c d q).scale (-1))

def check (a b c d : ℤ) (p q : Poly) (l : ℤ) :=
  decide (p.length ≤ 77) && decide (q.length ≤ 77) &&
    scan width 153 (bit 940) (residual a b c d p q l)

set_option exponentiation.threshold 16384

theorem sound (hc : check a₀ b₀ c₀ r₀ A P₀ l₀ = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |l₀*value A 120 (arg a₀ b₀ x)-value P₀ 120 (arg c₀ r₀ x)| ≤ 1/2^84 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Calyx.scan_eq] at hc
  have hh : Exact width (residual a₀ b₀ c₀ r₀ A P₀ l₀) (fun y =>
      (bit 940:ℝ)*2^92*(l₀*value A 120 (arg a₀ b₀ y)-value P₀ 120 (arg c₀ r₀ y))) := by
    apply (((trans_ok a₀ b₀ (A:=A) hc.1.1).scale l₀).plus
      ((trans_ok c₀ r₀ (A:=P₀) hc.1.2).scale (-1))).congr
    intro y
    have ha : (scale:ℝ)^76 = (2:ℝ)^912 := by
      rw [scale,Int.cast_pow,Int.cast_ofNat,← pow_mul]
    rw [ha,Calyx.bit_eq,Nat.cast_pow,Nat.cast_ofNat,value,value]
    push_cast
    ring
  have he := hh.bound hc.2 hx
  have ht : (0:ℝ) < bit 940 := by rw [Calyx.bit_eq];positivity
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(bit 940:ℝ)*2^92),
    mul_assoc,mul_comm (↑(153:ℕ):ℝ)] at he
  replace he := le_of_mul_le_mul_left he ht
  push_cast at he
  linarith only [he]

end
end VortexM2.Cassis
