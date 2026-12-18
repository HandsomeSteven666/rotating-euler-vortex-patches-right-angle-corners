import VortexM2.SorbusDeriv

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

def site (y : ℝ) := Limit.angle (place 6 y)
def cut (d : ℝ) := Real.exp (Sap.time d-20)

theorem site_eq (y : ℝ) : site y = Grove.angle (14+5*y) := by
  rw [site,show place 6 y = 10+(20-10)*((y+1)/2) from rfl,Limit.angle,Grove.angle]
  congr 2
  ring

theorem outer (y : ℝ) : Sap.time (site y) = 14+5*y := by
  rw [site_eq,Sap.time,Grove.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

theorem window (hy : y ∈ Icc (-1:ℝ) 1) : Ulmus.window (site y) :=
  Ulmus.later (by decide : 6 ≤ 6) hy

theorem twenty : Grove.angle 20 ≤ 7/10^9 := by
  have hp : (2718/1000:ℝ)^20 ≤ Real.exp 20 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem coordinate (hd : 0 < d) (hx : 0 < x) :
    Grove.angle (time d x) = d*x := by
  have h := Grove.recover hd
  rw [Grove.angle] at h
  rw [time,Grove.angle,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log hx,← mul_assoc,
    mul_right_comm,h]

theorem at_cut (d : ℝ) : time d (cut d) = 20 := by
  rw [time,cut,Real.log_exp]
  ring

theorem product (hd : 0 < d) : d*cut d ≤ 7/10^9 := by
  rw [← coordinate hd (show 0 < cut d from Real.exp_pos _),at_cut]
  exact twenty

theorem inside (hy : y ∈ Icc (-1:ℝ) 1) : cut (site y) ∈ Icc start 96 := by
  rw [cut,outer]
  constructor
  · have h : Real.exp 11 ≤ (3:ℝ)^11 := by
      rw [show (11:ℝ) = (11:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
    refine le_trans ?_ (Real.exp_le_exp.mpr (by linarith only [hy.1] :
      -(11:ℝ) ≤ 14+5*y-20))
    rw [Real.exp_neg,← one_div]
    exact le_trans (by norm_num [Lime.start])
      (one_div_le_one_div_of_le (Real.exp_pos _) h)
  exact le_trans (Real.exp_le_one_iff.mpr (by linarith only [hy.2])) (by norm_num)

theorem reach (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Icc (cut (site y)) 96) :
    time (site y) x ∈ Icc (4:ℝ) 20 := by
  have hp : 0 < cut (site y) := Real.exp_pos _
  have hl := Real.log_le_log (hp.trans_le hx.1) hx.2
  have hr := Real.log_le_log hp hx.1
  rw [cut,Real.log_exp] at hr
  rw [time]
  constructor
  · rw [outer]
    linarith only [hy.1,hl,Graded.ninety_six.2]
  linarith only [hr]

end
end VortexM2.Sorbus
