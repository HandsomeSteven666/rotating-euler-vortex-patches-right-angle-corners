import VortexM2.ReedIntegral

open Filter Set
namespace VortexM2.Sage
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

def scale : ℤ := 2^110
def point (z : ℤ) := (z:ℝ)/2^110

def part (z : ℤ) : ℕ → ℤ → ℤ → Poly → ℤ
  | _, _, _, [] => 0
  | i, u, v, a::q => a*u*scale^(51-i) + part z (i+1) v (2*z*v-scale^2*u) q

def sample (z : ℤ) (p : Poly) := part z 0 1 z p

def symbol (z : ℤ) (i : ℕ) := (scale:ℝ)^i*chebEval i (point z)

variable {z₀ c₀ c₁ : ℤ}

theorem next (hu : (c₀:ℝ) = symbol z₀ i) (hv : (c₁:ℝ) = symbol z₀ (i+1)) :
    (↑(2*z₀*c₁-scale^2*c₀:ℤ):ℝ) = symbol z₀ (i+2) := by
  push_cast
  rw [hu,hv]
  simp only [symbol,chebEval,point,pow_succ,scale]
  push_cast
  ring

theorem part_eq (hu : (c₀:ℝ) = symbol z₀ i) (hv : (c₁:ℝ) = symbol z₀ (i+1))
    (hl : i+A.length ≤ 52) :
    (part z₀ i c₀ c₁ A:ℝ) = (scale:ℝ)^51*(terms i A).eval (point z₀) := by
  induction A generalizing c₀ c₁ i with
  | nil => simp [part,terms]
  | cons a q ih =>
    rw [List.length_cons] at hl
    rw [part,Int.cast_add,ih hv (next hu hv) (by omega),terms,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,← chebEval_eq_poly,Int.cast_mul,Int.cast_mul,
      Int.cast_pow,hu,symbol,mul_add]
    congr 1
    rw [show (a:ℝ)*((scale:ℝ)^i*chebEval i (point z₀))*(scale:ℝ)^(51-i) =
      (scale:ℝ)^i*(scale:ℝ)^(51-i)*(a*chebEval i (point z₀)) by ring,
      ← pow_add,Nat.add_sub_of_le (show i ≤ 51 by omega)]

theorem sample_eq (z : ℤ) (hl : A.length ≤ 52) :
    (sample z A:ℝ) = (scale:ℝ)^51*(terms 0 A).eval (point z) := by
  refine part_eq ?_ ?_ (show 0+A.length ≤ 52 by simpa using hl)
  · simp [symbol,chebEval]
  simp only [symbol,chebEval,pow_one,point,scale]
  push_cast
  ring

end
end VortexM2.Sage
