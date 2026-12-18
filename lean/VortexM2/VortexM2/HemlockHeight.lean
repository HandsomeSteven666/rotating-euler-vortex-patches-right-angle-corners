import VortexM2.HemlockSites

open Filter Set
namespace VortexM2.Hemlock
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

open Spruce (Pair row atY)
open Density (mass)

def delta (w : ℕ) := Wall.add [2^102] (row w)
def light (q : Pair) := decide (mass (delta q.r)+mass (delta q.i) ≤ 2^98)

theorem light_top (hm : m ∈ Icc 2 3) : light (top m) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem sum_bound (hy : y ∈ Icc (-1:ℝ) 1) (p : Poly) (i : ℕ) :
    |(terms i p).eval y| ≤ (mass p:ℝ) := by
  induction p generalizing i with
  | nil => simp [mass,terms]
  | cons a p ih =>
    rw [mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs,terms,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,← chebEval_eq_poly]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one i hy.1 hy.2)

theorem offset (w : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atY w y+1| ≤ (mass (delta w):ℝ)/2^102 := by
  have he : (terms 0 (delta w)).eval y = (terms 0 (row w)).eval y+2^102 := by
    unfold delta
    cases row w <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring
  have hh := sum_bound hy (delta w) 0
  rw [he] at hh
  rw [atY,Calyx.value,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

def high (m : ℕ) (y : ℝ) := (top m).val y

theorem size (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    1 ≤ ‖high m y‖ ∧ ‖high m y‖ ≤ 7/4 := by
  have hv := light_top hm
  rw [light,decide_eq_true_eq] at hv
  have hm' : (mass (delta (top m).r):ℝ)+mass (delta (top m).i) ≤ 2^98 := by exact_mod_cast hv
  have hd : ‖high m y-Aspen.linear 1‖ ≤ 1/16 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [Complex.sub_re,Complex.sub_im,Aspen.linear,high,Pair.val]
    exact (add_le_add (offset _ hy) (offset _ hy)).trans (by linarith only [hm'])
  have he : ‖Aspen.linear 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Aspen.linear]
  have hl := Willow.norm_le_norm_sub_add (Aspen.linear 1) (high m y)
  rw [norm_sub_rev] at hl
  have lr : 4/3 ≤ ‖Aspen.linear 1‖ := by nlinarith only [he,norm_nonneg (Aspen.linear 1)]
  have ur : ‖Aspen.linear 1‖ ≤ 3/2 := by nlinarith only [he]
  exact ⟨by linarith only [lr,hl,hd],(Willow.norm_le_norm_sub_add _ (Aspen.linear 1)).trans
    (by linarith only [hd,ur])⟩

end
end VortexM2.Hemlock
