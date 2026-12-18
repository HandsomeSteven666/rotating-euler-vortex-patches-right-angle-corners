import VortexM2.DaphneLine

open Filter Set
namespace VortexM2.Daphne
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
open Petal (sub sub_ok mul mul_ok bounded entries)
open Ilex (add add_ok int_ok number number_ok repack)
open Buxus (input index eAt speedAt point ratio v pointCode ratioCode)
open Laburnum (tableAt atX liftP)
open Cassis (Vector)
open Density (mass)
open Bud (scalar scalar_ok)
open Calyx (image)
variable {u₀ w₀ : ℕ} {p : Bool} {c : Vector} {w : List Vector}

def row (w : List Vector) (n : ℕ) : Vector := w.getD n ⟨0,0⟩
def view (w : List Vector) (z : ℝ) (n : ℕ) := liftP (row w n) z

def residual (m j : ℕ) (p : Bool) (w : List Vector) (n : ℕ) :=
  let u := ((lam m j p).times (vec m j)).times (code (row w (n+1)))
  let t := mul (code (row w n)) (2^218)
  add (mul (inputCode m j p n) (2^109)) (mul (sub u t) (den n))

def check (m j : ℕ) (p : Bool) (w : List Vector) (n : ℕ) :=
  light m j p n && light m j p (n+1) && size (row w n) && size (row w (n+1)) &&
    bounded (residual m j p w n) 457 (2^246)

def gap (m j : ℕ) (p : Bool) (w : List Vector) (n : ℕ) (z : ℝ) :=
  Syringa.line (eAt m j z) (speedAt m j p z) (moment m j p z) n+
    (speedAt m j p z:ℂ)*v m j z*view w z (n+1)-view w z n

theorem exact_residual (m j : ℕ) (p : Bool) (w : List Vector) (n : ℕ) :
    Represents (residual m j p w n) (2^319) (fun z => (den n:ℂ)*gap m j p w n z) := by
  have hv := ((lam_ok m j p).times (vec_ok m j)).times (code_ok (row w (n+1)))
  have ht := mul_ok (code_ok (row w n)) (2^218)
  have hi := mul_ok (input_ok m j p n) (2^109)
  rw [Int.cast_pow,Int.cast_ofNat,show (2:ℝ)^218*2^101 = 2^319 by norm_num] at ht
  rw [Int.cast_pow,Int.cast_ofNat,show (2:ℝ)^109*(2^109*2^101) = 2^319 by norm_num] at hi
  rw [show (2:ℝ)^109*2^109*2^101 = 2^319 by norm_num] at hv
  apply repack (add_ok hi (int_ok (sub_ok hv ht) (den n)))
  intro z
  rw [gap,view,view]
  ring

theorem sound (hy : y ∈ Icc (-1:ℝ) 1) (hc : check m j p w n = true) :
    Syringa.Valid (eAt m j y) (speedAt m j p y) (v m j y)
      (moment m j p y) (view w y) n := by
  simp only [check,Bool.and_eq_true] at hc
  refine ⟨coeff_bound hy hc.1.1.1.1,coeff_bound hy hc.1.1.1.2,size_ok hy hc.1.1.2,
    size_ok hy hc.1.2,?_⟩
  have hh := Petal.packed (exact_residual m j p w n) (by positivity) hc.2 hy
  rw [norm_mul] at hh
  change ‖gap m j p w n y‖ ≤ _
  have hb := mul_le_mul_of_nonneg_right (den_min n) (norm_nonneg (gap m j p w n y))
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at hh
  linarith only [hb,hh]

end
end VortexM2.Daphne
