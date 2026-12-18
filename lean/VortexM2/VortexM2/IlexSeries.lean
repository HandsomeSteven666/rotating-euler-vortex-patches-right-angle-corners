import VortexM2.YewFlux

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

def inv (k : ℕ) : ℂ := 1/↑(k+1 : ℕ)

def tail (z : ℂ) (k : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => z*(inv k-tail z (k+1) n)

theorem decompose (z : ℂ) (k n : ℕ) :
    Complex.logTaylor (k+1+n) z = Complex.logTaylor (k+1) z + (-1:ℂ)^k*z^k*tail z k n := by
  induction n generalizing k with
  | zero => simp [tail]
  | succ n ih =>
    rw [show k+1+(n+1) = k+1+1+n by omega,ih (k+1),Complex.logTaylor_succ (k+1),
      Pi.add_apply,tail,inv,pow_succ (-1:ℂ) (k+1),pow_succ (-1:ℂ) k,pow_succ z k]
    ring

theorem series (z : ℂ) (n : ℕ) : Complex.logTaylor (n+1) z = tail z 0 n := by
  rw [show n+1 = 0+1+n by omega,decompose]
  norm_num [Complex.logTaylor,Finset.sum_range_succ]

theorem inv_norm (k : ℕ) : ‖inv k‖ ≤ 1 := by
  rw [inv,norm_div,norm_one,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) k]

end
end VortexM2.Ilex
