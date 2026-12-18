import VortexM2.CalyxTransform

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {a₀ b₀ : ℤ} {b₁ : Block} {w l : ℕ}

theorem trans_ok (a b : ℤ) (hl : A.length ≤ 77) :
    Exact width (transform a b A) (fun x => (scale:ℝ)^76*(terms 0 A).eval (arg a b x)) := by
  have he : Exact width (scalar 1) (symbol a b 0) := by
    apply (scalar_ok _ _).congr
    intro x
    simp [symbol,chebEval]
  exact encode he (input a b) (by omega)

theorem normalized (j : ℕ) (y z : ℝ) :
    (scale:ℝ)^76*y + (-(↑(bit (8479+j)):ℤ):ℤ)*(2*z) =
      (bit (8498+j):ℝ)*2^90*(y/2^j-z/2^108) := by
  have ha : (scale:ℝ)^76 = (2:ℝ)^8588 := by
    rw [scale,Int.cast_pow,Int.cast_ofNat,← pow_mul]
  rw [ha,Int.cast_neg,Int.cast_natCast,bit_eq,bit_eq,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,pow_add,show (8588:ℕ) = 8479+109 by decide,
    show (8498:ℕ) = 8479+19 by decide,pow_add,pow_add]
  field_simp
  ring

def value (p : Poly) (l : ℕ) (x : ℝ) := (terms 0 p).eval x/2^l

theorem isolate {j : ℕ} {z : ℝ} (ht : (0:ℝ) < j)
    (hh : |(j:ℝ)*2^90*z| ≤ (↑(153:ℕ):ℝ)*↑j) : |z| ≤ 1/2^82 := by
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < j*2^90),
    mul_assoc,mul_comm (↑(153:ℕ):ℝ)] at hh
  replace hh := le_of_mul_le_mul_left hh ht
  push_cast at hh
  linarith only [hh]

theorem representation (a b : ℤ) (p : Poly) (j w : ℕ) (hl : p.length ≤ 77) :
    Exact width (delta a b p j w)
      (fun x => (bit (8498+j):ℝ)*2^90*(value p j (arg a b x)-image w x)) := by
  have hp : (row w).length ≤ 76+1 := Frond.length _ _
  unfold delta
  apply ((trans_ok a b hl).plus
    ((Frond.exact_cheb width hp).scale (-↑(bit (8479+j))))).congr
  intro x
  exact normalized j ((terms 0 p).eval (arg a b x)) ((terms 0 (row w)).eval x)

theorem sound (hc : check a₀ b₀ A l w = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |value A l (arg a₀ b₀ x)-image w x| ≤ 1/2^82 := by
  unfold check at hc
  have hh := Bool.and_eq_true_iff.mp hc
  have ht := of_decide_eq_true hh.1
  have hd := hh.2
  rw [scan_eq] at hd
  have hn : (0:ℝ) < bit (8498+l) := by rw [bit_eq]; positivity
  exact isolate hn ((representation a₀ b₀ A l w ht).bound (n:=153) (q:=bit (8498+l)) hd hx)

end
end VortexM2.Calyx
