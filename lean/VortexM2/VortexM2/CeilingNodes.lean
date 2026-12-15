import VortexM2.CeilingLower

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

open FiniteCert

theorem coord : hatCoord (1/100) ∈ Ioo (262/1000) (2686/10000) := by
  have hd := phase (d := 1/100) ⟨by norm_num,le_rfl⟩
  have hz := Wall.z6 hd le_rfl
  have he : 160 ≤ Real.exp (26/5) := by
    rw [show (26/5:ℝ) = (5:ℕ)*1+1/5 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) Tip.exp1 5)
      (Real.add_one_le_exp _) (by norm_num) (by positivity))
  have ha := Wall.qfrac hd.1.le (r := 99/100) (by linarith [Real.pi_gt_three])
  have hl : -(26/5) ≤ Real.log (centerArg (1/100)) := by
    apply (Real.le_log_iff_exp_le (centerArg_pos hd.1 hd.2)).mpr
    rw [Real.exp_neg]
    apply le_trans (inv_anti₀ (by norm_num) he)
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [ha,Real.pi_lt_d2]
  have hb : 5/31 ≤ centerZ (1/100) := by
    have hp := (centerZ_range hd.1 hd.2).1
    rw [centerZ,if_neg hd.1.ne',inv_pos] at hp
    rw [centerZ,if_neg hd.1.ne',← one_div,le_div_iff₀ hp]
    linarith
  apply Corner.limits (x := 412/1000) (y := 4215/10000)
    (show centerZ (1/100) ∈ Icc (5/31) (1/6) from ⟨hb,hz.2⟩)
  · constructor <;> linarith [Real.pi_gt_three]
  · constructor <;> linarith [Real.pi_gt_three]
  · exact (Corner.sine_upper (by norm_num : (0:ℝ) ≤ 412/1000)).trans
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · exact le_trans ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num))
      (sin_cubic_lower (by norm_num : (0:ℝ) ≤ 4215/10000))
  · linarith [Real.pi_lt_d4]
  linarith [Real.pi_gt_d2]

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem knots : Corner.Covered M2.mesh_ok.mesh 27 (1/100) :=
  Corner.from_width _ (by decide) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ coord
    262000000000000000 268600000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem two_knot (i : Idx) (hi : i.val < 27) :
    Low.diag 2 old (M2.mesh_ok.mesh.point i) ∈ Icc (1/40:ℝ) (2/5) :=
  local_diag ((knots i).mpr hi)

theorem all_upper (i : Idx) : |Low.diag 2 old (M2.mesh_ok.mesh.point i)| ≤ 2/5 := by
  have hp := Corner.point_pos M2.mesh_ok.mesh i
  rw [Low.diag,if_neg hp.ne',← boundary_two]
  exact absolute ⟨hp,(M2.mesh_ok.mesh.point i).2.2⟩

#print axioms two_knot
#print axioms all_upper

end
end VortexM2.Ceiling
