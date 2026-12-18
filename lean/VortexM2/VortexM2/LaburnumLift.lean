import VortexM2.LaburnumCodes

open Filter Set
namespace VortexM2.Laburnum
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

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

def atX (w : ℕ) (x : ℝ) := (terms 0 (Petal.entries w)).eval x/2^100
def rate (w i : ℕ) (x : ℝ) :=
  (terms 0 (Petal.entries w)).derivative.eval x*(2/Sap.span i)/2^100

def liftP (v : Vector) (x : ℝ) : ℂ := ⟨atX v.r x,atX v.i x⟩
def rateP (v : Vector) (i : ℕ) (x : ℝ) : ℂ := ⟨rate v.r i x,rate v.i i x⟩
def valueB (m i : ℕ) (x : ℝ) (n : ℕ) :=
  liftP (tableAt m i n) x-rateP (tableAt m i n) i x

theorem line_ok (w : ℕ) (hi : i < 9) :
    Exact field (line w i) (fun x => 2^105*(atX w x-rate w i x)) := by
  apply (((Petal.code_ok w).scale 16).plus
    ((Petal.rate_ok w (show i < 10 by omega)).scale (-1))).congr
  intro x
  rw [Petal.slope,Stem.inverse]
  unfold atX rate Petal.poly
  push_cast
  ring

theorem b_ok (m : ℕ) (hi : i < 9) (n : ℕ) :
    Represents (bCode m i n) (2^105) (fun x => valueB m i x n) :=
  ⟨line_ok _ hi,line_ok _ hi⟩

theorem derive (w i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => atX w (position i s)) (rate w i (position i t)) t := by
  have hd : HasDerivAt (position i) (2/Sap.span i) t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const (knot i)).const_mul
      (2/Sap.span i)).sub_const 1)
  exact (((terms 0 (Petal.entries w)).hasDerivAt (position i t)).comp t hd).div_const _

theorem lift_deriv (v : Vector) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => liftP v (position i s)) (rateP v i (position i t)) t := by
  have he := (derive v.r i t).ofReal_comp.add ((derive v.i i t).ofReal_comp.mul_const I)
  convert he using 1
  · funext x
    apply Complex.ext <;> simp [liftP]
  · apply Complex.ext <;> simp [rateP]

theorem agree (h : joint w v = true) :
    liftP w 1 = liftP v (-1) := by
  simp only [joint,Bool.and_eq_true,decide_eq_true_eq,Petal.finish,Petal.first] at h
  simp only [liftP,atX,Sap.ends_right,Sap.ends_left,h.1,h.2,Nat.cast_zero,
    Polynomial.Chebyshev.T_zero,Polynomial.eval_one,one_mul]

end
end VortexM2.Laburnum
