import VortexM2.IlexSeries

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

variable {D N : ℂ}

def Step (k : ℕ) (D N W U : ℂ) :=
  ‖(↑(k+1 : ℕ):ℂ)*(D*W+N*U)-N‖ ≤ 1/2^68

theorem reduce (hs : Step k D N W U) : ‖D*W-N*(inv k-U)‖ ≤ 1/2^68 := by
  have hi : (↑(k+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : D*W-N*(inv k-U) = inv k*(↑(k+1 : ℕ)*(D*W+N*U)-N) := by
    rw [mul_sub (inv k),← mul_assoc (inv k),inv,one_div,inv_mul_cancel₀ hi]
    ring
  rw [he,norm_mul]
  exact (mul_le_mul (inv_norm k) hs (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem step (hr : Yew.Ratio z D N) (hs : Step k D N W U)
    (hu : ‖U‖ ≤ 2) : ‖W-z*(inv k-U)‖ ≤ 1/2^66 := by
  have ht : ‖inv k-U‖ ≤ 3 :=
    (norm_sub_le _ _).trans ((add_le_add (inv_norm k) hu).trans (by norm_num))
  refine (le_mul_of_one_le_left (norm_nonneg _) hr.denom).trans ?_
  rw [← norm_mul,show D*(W-z*(inv k-U)) =
    D*W-N*(inv k-U)-(D*z-N)*(inv k-U) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (reduce hs) (mul_le_mul hr.err ht (norm_nonneg _) (by norm_num))).trans
    (by norm_num)

theorem extend (hr : Yew.Ratio z D N) (hs : Step k D N W U)
    (hu : Willow.Close (tail z (k+1) n) U 2 (1/2^65)) :
    Willow.Close (tail z k (n+1)) W 2 (1/2^65) := by
  have hh := step hr hs hu.approx
  have hc := (Willow.same hr.small).mul ((Willow.same (inv_norm k)).sub hu)
  rw [tail]
  refine Willow.close hc.exact ?_ (by norm_num)
  rw [norm_sub_rev] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hc.gap hh).trans (by norm_num))

end
end VortexM2.Ilex
