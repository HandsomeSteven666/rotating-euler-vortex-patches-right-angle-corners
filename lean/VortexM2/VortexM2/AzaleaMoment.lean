import VortexM2.AzaleaSpin

open Filter Set
namespace VortexM2.Azalea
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

open Willow (Close)
open Sorbus (site)
open Acer (moment)

def strand (W R : ℂ) (n : ℕ) := W^n*R
def value (m n : ℕ) (y : ℝ) := strand ((spin m).val y) (Acacia.turn m true y) n
def realVal (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (y : ℝ) := strand (g m F y) (v m F y) n

theorem strand_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    Close (realVal m F n y) (value m n y) 2 (1/2^74) := by
  induction n with
  | zero =>
    simp only [realVal,value,strand,pow_zero,one_mul]
    exact Acacia.direction hp hy true
  | succ n ih =>
    have h := (spin_ok hp hy).mul ih
    simp only [realVal,value,strand,pow_succ',mul_assoc] at h ⊢
    exact ⟨h.exact.trans (by norm_num),h.approx.trans (by norm_num),h.gap.trans (by norm_num)⟩

theorem real_moment (n : ℕ) (e : ℝ) (U : ℂ) :
    (e:ℂ)^n*moment (n+1) U = (↑(2*(strand ((e:ℂ)*(-U)) (-U) n).re:ℝ):ℂ) := by
  have ht (Z : ℂ) : conj Z + Z = ↑(2*Z.re:ℝ) := by
    apply Complex.ext <;> simp
    ring
  rw [← ht]
  simp only [strand,mul_pow,moment,Maple.pick,if_true,Bool.false_eq_true,if_false,
    map_mul,map_pow,map_neg,Complex.conj_ofReal,pow_succ]
  ring

def pieces (R : ℕ → ℝ) (B : ℕ → ℝ) : ℝ :=
  R 1 * (-30*B 0+60*B 1) + R 2 * (-40*B 1-20*B 2) +
  R 3 * (15*B 2+10*B 3) + R 4 * (-8*B 3-6*B 4) + R 5 * (5*B 4+4*B 5)

theorem parts_formula (e : ℝ) (U : ℂ) (B : ℕ → ℂ) :
    30*(Ulmus.mix e U B).re =
      pieces (fun n => (strand ((e:ℂ)*(-U)) (-U) n).re) (fun n => (B n).re) := by
  have h := real_moment 1 e U
  rw [pow_one,show (1:ℕ)+1 = 2 by decide] at h
  rw [Ulmus.mix,h,real_moment 2,real_moment 3,real_moment 4,real_moment 5]
  norm_num [pieces,Complex.div_ofNat_re,Complex.re_ofReal_mul]
  ring

theorem correction_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    30*Sorbus.correction m F y =
      pieces (fun n => (realVal m F n y).re) (fun n => amount m n y) := by
  rw [Sorbus.correction,Sorbus.primitive,Sorbus.linear,Sorbus.responseAt,
    Sorbus.responseAt,mul_sub,parts_formula,parts_formula]
  norm_num [pieces,realVal,g,v,amount,abscissa,source,Prunus.liftP,Complex.re_ofReal_mul]
  ring

def adj (m : ℕ) (y : ℝ) :=
  pieces (fun n => (value m n y).re) (fun n => term m n y)/30

end
end VortexM2.Azalea
