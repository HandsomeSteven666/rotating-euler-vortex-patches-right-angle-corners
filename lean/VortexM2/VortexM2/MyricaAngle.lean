import VortexM2.MyricaShift

open Filter Set
namespace VortexM2.Myrica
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
theorem small_angle (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (↑(site y/m:ℝ)) (theta m y) (1/40) (1/2^76) := by
  refine Willow.close (α:=1/48) ?_ (angle_ok hp hy).gap (by norm_num)
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn := two_pos.trans_le hm
  have ht : 9/2 ≤ outer y := by rw [outer];linarith only [hy.1]
  have he : 79 ≤ Real.exp (outer y) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    refine le_trans ?_ (Real.exp_le_exp.mpr (by linarith only [ht] : 9 ≤ outer y+outer y))
    rw [show (9:ℝ) = (9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (79:ℝ)^2 ≤ (27/10)^9) (pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) _)
  have hs : 0 < site y := (phase (outer_mem hy)).1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hs hn),div_le_iff₀ hn,site,
    Grove.angle,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.pi_lt_d2,mul_le_mul hm he (by norm_num) hn.le]
theorem log96 : 9/2 ≤ Real.log 96 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq (Real.exp _),← Real.exp_add,show (9:ℝ)/2+9/2 = (9:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 272/100 by linarith only [Real.exp_one_lt_d9]) _).trans (by norm_num)

def axis (i : ℕ) (y : ℝ) := ((place i y-1)*4-27)/9

theorem at_axis (i : ℕ) (y : ℝ) : site (axis i y) = Limit.angle (place i y) := by
  rw [site,Grove.angle,outer,axis,Limit.angle]
  congr 2
  ring

theorem fits_axis (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    axis i y ∈ Icc (-1:ℝ) 1 := by
  have ht := Laburnum.span hi hy
  rw [Aspen.time_angle] at ht
  rw [axis]
  constructor <;> linarith only [ht.1,ht.2,log96]

end
end VortexM2.Myrica
