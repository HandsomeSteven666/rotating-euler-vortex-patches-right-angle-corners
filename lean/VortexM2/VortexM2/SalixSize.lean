import VortexM2.SalixMultiply

open Filter Set
namespace VortexM2.Salix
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

open Density (mass)
open Hemlock (sum_bound)
open Willow (Close)
def delta (w : ℕ) := Wall.add [2^120] (entries w)
def light (p : Vector) := decide (16*(mass (delta p.r)+mass (delta p.i)) ≤ 9*2^120)

theorem narrow (hm : m ∈ Icc 2 3) : light (data m).v = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem offset (w : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |poly w y+1| ≤ (mass (delta w):ℝ)/2^120 := by
  have he : (terms 0 (delta w)).eval y = (terms 0 (entries w)).eval y+2^120 := by
    unfold delta
    cases entries w <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring
  have hh := sum_bound hy (delta w) 0
  rw [he] at hh
  rw [poly,Calyx.value,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem bound (hm : m ∈ Icc 2 3) (ht : t ∈ Icc (4:ℝ) 20) :
    ‖(data m).v.val t‖ ≤ 199/100 := by
  have hv := narrow hm
  rw [light,decide_eq_true_eq] at hv
  have h : 16*((mass (delta (data m).v.r):ℝ)+mass (delta (data m).v.i)) ≤ 9*2^120 := by
    exact_mod_cast hv
  have hd : ‖(data m).v.val t-Aspen.linear 1‖ ≤ 9/16 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [Complex.sub_re,Complex.sub_im,Aspen.linear,Vector.val,Vector.eval]
    exact (add_le_add (offset _ (inside ht)) (offset _ (inside ht))).trans (by linarith only [h])
  exact (Willow.norm_le_norm_sub_add _ _).trans ((add_le_add hd Acer.baseline).trans (by norm_num))

theorem phase (ht : t ∈ Icc (4:ℝ) 20) : Grove.angle t ∈ Ioc (0:ℝ) (3/50) := by
  have hh : (27/10:ℝ)^4 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv]
  exact ⟨by positivity,(div_le_iff₀ (Real.exp_pos _)).mpr (by
    linarith only [Real.pi_lt_d2,hh.trans (Real.exp_le_exp.mpr ht.1)])⟩

end
end VortexM2.Salix
