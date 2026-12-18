import VortexM2.TamarixFit

open Filter Set
namespace VortexM2.Tamarix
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

open Salix (valid light delta offset)
open Density (mass)
set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false


theorem v2 : valid data2 = true := by decide +kernel
theorem v3 : valid data3 = true := by decide +kernel

theorem verified (hm : m ∈ Icc 2 3) : valid (data m) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact v2
  exact v3

theorem narrow (hm : m ∈ Icc 2 3) : light (data m).v = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem bound (hm : m ∈ Icc 2 3) (ht : t ∈ Icc (9:ℝ) 25) :
    ‖(data m).v.eval (loc t)‖ ≤ 199/100 := by
  have hv := narrow hm
  rw [light,decide_eq_true_eq] at hv
  have h : 16*((mass (delta (data m).v.r):ℝ)+mass (delta (data m).v.i)) ≤ 9*2^120 := by
    exact_mod_cast hv
  have hd : ‖(data m).v.eval (loc t)-Aspen.linear 1‖ ≤ 9/16 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [Complex.sub_re,Complex.sub_im,Aspen.linear,Salix.Vector.eval]
    exact (add_le_add (offset _ (inside ht)) (offset _ (inside ht))).trans (by linarith only [h])
  exact (Willow.norm_le_norm_sub_add _ _).trans ((add_le_add hd Acer.baseline).trans (by norm_num))

theorem phase (ht : t ∈ Icc (9:ℝ) 25) : Grove.angle t ∈ Ioc (0:ℝ) (3/50) := by
  have hh : (27/10:ℝ)^4 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv]
  exact ⟨by positivity,(div_le_iff₀ (Real.exp_pos _)).mpr (by
    linarith only [Real.pi_lt_d2,hh.trans (Real.exp_le_exp.mpr (by linarith only [ht.1] : 4 ≤ t))])⟩

end
end VortexM2.Tamarix
