import VortexM2.DaphneSource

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

def den : ℕ → ℤ
  | 0 => 1
  | n+1 => ((n+1:ℕ):ℤ)*(↑(n+2:ℕ))*(↑(n+3:ℕ))
def left : ℕ → ℤ
  | 0 => -1
  | n+1 => 4*(↑(n+2:ℕ))
def right : ℕ → ℤ
  | 0 => 2
  | n+1 => 4*(↑(n+1:ℕ))

theorem den_min (n : ℕ) : 1 ≤ ‖(den n:ℂ)‖ := by
  have h₁ (k : ℕ) : 1 ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ k+1)
  cases n with
  | zero => simp [den]
  | succ n =>
    simp only [den,Int.cast_mul,Int.cast_natCast,norm_mul,Complex.norm_natCast]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (h₁ n) (h₁ (n+1))) (h₁ (n+2))

theorem line_eq (n : ℕ) (e r : ℝ) (b₀ : ℕ → ℂ) :
    (left n:ℂ)*((e:ℂ)*b₀ n)+(right n:ℂ)*((r:ℂ)*b₀ (n+1)) =
      (den n:ℂ)*Syringa.line e r b₀ n := by
  cases n with
  | zero => simp only [left,right,den,Syringa.line];push_cast;ring
  | succ n =>
    have h₁ (k : ℕ) : (↑(k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h₂ := h₁ (n+1)
    have h₃ := h₁ (n+2)
    have h₀ := h₁ n
    simp only [left,right,den,Syringa.line,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    have hg {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (S T : ℂ) :
        4*b*S+4*a*T = a*b*c*(4*(S/a+T/b)/c) := by
      field_simp
      ring
    exact hg h₀ h₂ h₃ _ _

def inputCode (m j : ℕ) (p : Bool) (n : ℕ) :=
  add (mul ((angle m j).times (basis m j p n)) (left n))
    (mul ((lam m j p).times (basis m j p (n+1))) (right n))

def moment (m j : ℕ) (p : Bool) (z : ℝ) (n : ℕ) := coeff m j p n z

theorem input_ok (m j : ℕ) (p : Bool) (n : ℕ) :
    Represents (inputCode m j p n) (2^109*2^101) (fun z =>
      (den n:ℂ)*Syringa.line (eAt m j z) (speedAt m j p z) (moment m j p z) n) := by
  apply repack (add_ok (int_ok ((angle_ok m j).times (basis_ok m j p n)) (left n))
    (int_ok ((lam_ok m j p).times (basis_ok m j p (n+1))) (right n)))
  intro z
  exact line_eq n (eAt m j z) (speedAt m j p z) (moment m j p z)

end
end VortexM2.Daphne
