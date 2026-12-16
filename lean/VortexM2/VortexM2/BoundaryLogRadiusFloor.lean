import VortexM2.BoundaryLogArcMargin

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem radius_floor (hm : 2 ≤ m) (ht : t ≤ 5*Real.pi) :
    1/(3:ℝ)^10 ≤ rad m t := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hd := two_pos.trans_le hp
  have hh : Real.exp 10 ≤ (3:ℝ)^10 := by
    rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 10
  rw [Primitive.rad,Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr ?_).trans hh)
  rw [div_le_iff₀ hd]
  linarith only [hp,ht,Real.pi_lt_four]

theorem angle_floor (hl : L ≤ 128) : (1:ℝ)/2^200 ≤ Limit.angle L := by
  have hh : Real.exp (L-1) ≤ (3:ℝ)^127 := by
    refine (Real.exp_le_exp.mpr (by linarith only [hl] : L-1 ≤ 127)).trans ?_
    rw [show (127:ℝ) = (127:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 127
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv]
  refine le_trans (b:=3/3^127) (by norm_num) ?_
  exact div_le_div₀ Real.pi_pos.le Real.pi_gt_three.le (Real.exp_pos _) hh

theorem center_floor (hm : m ∈ Icc 2 3) (hd : 0 < d) (ht : t ≤ 5*Real.pi)
    (hx : Away (pad d) x) (hr : 0 ≤ r) (k : ℕ) :
    d/2^100 ≤ ‖(r:ℂ)-Primitive.center m k x t‖ := by
  have hv : 1 ≤ m := le_trans (by decide) hm.1
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hh := pad_pos hd
  rw [center]
  refine le_trans ?_ (orbit_gap hv hh hx (b:=rad m t) (Real.exp_pos _).le hr k)
  refine le_trans ?_ (div_le_div₀ (mul_nonneg hh.le (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (radius_floor hm.1 ht) hh.le)
    (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)))
  unfold pad
  linarith only [hd]

end
end VortexM2.BoundaryLog
