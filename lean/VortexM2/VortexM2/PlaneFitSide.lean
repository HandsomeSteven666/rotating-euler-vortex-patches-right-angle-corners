import VortexM2.LogFitProfile

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}

def side (a : ℝ) := gap ≤ |a| ∧ |a| ≤ 2*R

theorem side_ne (ha : side a) : a ≠ 0 :=
  abs_pos.mp (gi.trans_le ha.1)

theorem three (hu : Hol.Regular u) : side u ∧ side (u-1) ∧ side (u+1) := by
  have hp := Disk.positive hu.mem
  have h := Flat.u_bounds ⟨hp,hu.mem.2⟩
  refine ⟨⟨?_,?_⟩,⟨hu.gap,h.1⟩,⟨?_,h.2⟩⟩
  · rw [abs_of_pos hp]; exact hu.mem.1
  · rw [abs_of_pos hp]; linarith only [hu.mem.2,rp]
  · exact hu.mem.1.trans ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))

theorem fee (ha : side a) : Flat.fee a ≤ 200 := by
  have hl := Real.log_le_log gi ha.1
  have hu := Real.log_le_log (abs_pos.mpr (side_ne ha)) ha.2
  rw [gap, one_div, Real.log_inv, Real.log_pow, Real.log_abs] at hl
  rw [Real.log_abs, Real.log_mul (by norm_num) rp.ne'] at hu
  push_cast at hl
  have hh : |Real.log a| ≤ 50 := abs_le.mpr
    ⟨by linarith only [hl,Real.log_two_lt_d9],
      by linarith only [hu,Real.log_two_lt_d9,Bridge.logR]⟩
  unfold Flat.fee
  linarith only [hh]

abbrev span := Icc (-2:ℝ) (5*R)

theorem inside (hx : x ∈ span) : |x| ≤ 5*R :=
  abs_le.mpr ⟨by linarith only [hx.1,big], hx.2⟩

theorem anti_diff (ha : side a) (hx : x ∈ span) (hy : y ∈ span) :
    |logAnti a x - logAnti a y| ≤ 200 * |x-y| := by
  rw [← Primitive.log_integral (side_ne ha)]
  exact (Flat.fee_int (side_ne ha) ha.2 hy hx).trans
    (mul_le_mul_of_nonneg_right (fee ha) (abs_nonneg _))

theorem anti_bound (ha : side a) (hx : x ∈ span) : |logAnti a x| ≤ 1000*R := by
  have h := anti_diff ha hx (show (0:ℝ) ∈ span from ⟨by norm_num,by positivity⟩)
  have hz : logAnti a 0 = 0 := by simp [Primitive.logAnti]
  rw [hz, sub_zero, sub_zero] at h
  linarith only [h, inside hx]

end
end VortexM2.PlaneFit
