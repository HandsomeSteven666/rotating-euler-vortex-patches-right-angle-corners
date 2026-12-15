import VortexM2.LongArcLower
import VortexM2.CeilingNodes

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

open FiniteCert

theorem coord : hatCoord (1/100) ∈ Ioo (2645/10000) (2686/10000) := by
  have hd := Ceiling.phase (d := 1/100) ⟨by norm_num,le_rfl⟩
  have hz := Wall.z6 hd le_rfl
  have he : 160 ≤ Real.exp (51/10) := by
    rw [show (51/10:ℝ) = (5:ℕ)*1+1/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) (show (2718:ℝ)/1000 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 5)
      (Real.add_one_le_exp _) (by norm_num) (by positivity))
  have ha := Wall.qfrac hd.1.le (r := 99/100) (by linarith [Real.pi_gt_three])
  have hl : -(51/10) ≤ Real.log (centerArg (1/100)) := by
    apply (Real.le_log_iff_exp_le (centerArg_pos hd.1 hd.2)).mpr
    rw [Real.exp_neg]
    apply le_trans (inv_anti₀ (by norm_num) he)
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [ha,Real.pi_lt_d2]
  have hb : 10/61 ≤ centerZ (1/100) := by
    have hp := (centerZ_range hd.1 hd.2).1
    rw [centerZ,if_neg hd.1.ne',inv_pos] at hp
    rw [centerZ,if_neg hd.1.ne',← one_div,le_div_iff₀ hp]
    linarith
  apply Corner.limits (x := 416/1000) (y := 4215/10000)
    (show centerZ (1/100) ∈ Icc (10/61) (1/6) from ⟨hb,hz.2⟩)
  · constructor <;> linarith [Real.pi_gt_three]
  · constructor <;> linarith [Real.pi_gt_three]
  · exact (Corner.sine_upper (by norm_num : (0:ℝ) ≤ 416/1000)).trans
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · exact le_trans ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num))
      (sin_cubic_lower (by norm_num : (0:ℝ) ≤ 4215/10000))
  · linarith [Real.pi_lt_d4]
  linarith [Real.pi_gt_d2]

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem knots3 : Corner.Covered M3.mesh_ok.mesh 27 (1/100) :=
  Corner.from_width _ (by decide) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ Ceiling.coord
    262000000000000000 268600000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem knots4 : Corner.Covered M4.mesh_ok.mesh 64 (1/100) :=
  Corner.from_width _ (by decide) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ coord
    264500000000000000 268600000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem three_knot (i : Idx) (hi : i.val < 27) :
    88/1000 ≤ diag 3 (graph c3 0) (M3.mesh_ok.mesh.point i) :=
  lower3 ((knots3 i).mpr hi)

theorem four_knot (i : Idx) (hi : i.val < 64) :
    114/1000 ≤ diag 4 (graph c4 0) (M4.mesh_ok.mesh.point i) :=
  lower4 ((knots4 i).mpr hi)

#print axioms three_knot
#print axioms four_knot

end
end VortexM2.LongArc
