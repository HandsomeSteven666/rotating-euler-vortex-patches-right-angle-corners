import VortexM2.PoleDiagonal
import VortexM2.LongArcNodes

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open FiniteCert Scalar

theorem zcut : centerZ (9/10*Real.pi) ∈ Icc (99/100) (100/101) := by
  have hp : 0 < (9:ℝ)/10*Real.pi := by positivity
  have ha : centerArg (9/10*Real.pi) = 99/100 := by
    rw [centerArg,centerA]
    field_simp
    ring
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 99/100)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (99/100)⁻¹)
  rw [Real.log_inv] at h2
  have ht : 0 < 1-Real.log (99/100) := by linarith
  rw [centerZ,if_neg hp.ne',ha,← one_div,mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> linarith

theorem hat_cut : hatCoord (9/10*Real.pi) ∈ Ioo (929/1000) (938/1000) := by
  apply Corner.limits (x := Real.pi/2-11/100) (y := Real.pi/2-99/1000) zcut
  · constructor <;> linarith [Real.pi_gt_three]
  · constructor <;> linarith [Real.pi_gt_three]
  · rw [Real.sin_pi_div_two_sub]
    exact (cos4 (by norm_num : (0:ℝ) ≤ 11/100)).trans
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · rw [Real.sin_pi_div_two_sub]
    exact le_trans ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num))
      Real.one_sub_sq_div_two_le_cos
  · linarith [Real.pi_gt_d4]
  linarith [Real.pi_lt_d4]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem knots : Corner.Covered M4.mesh_ok.mesh 124 (9/10*Real.pi) :=
  Corner.from_width _ (by decide) ⟨by positivity,by linarith [Real.pi_pos]⟩ hat_cut
    929000000000000000 938000000000000000 (by decide +kernel) (by norm_num) (by norm_num)

theorem four_knot (i : Idx) (hi : i.val < 64 ∨ 124 ≤ i.val) :
    114/1000 ≤ diag 4 center (M4.mesh_ok.mesh.point i) := by
  rcases hi with hi|hi
  · exact LongArc.four_knot i hi
  apply lower4
  refine ⟨le_of_not_gt ?_,(M4.mesh_ok.mesh.point i).2.2⟩
  intro he
  exact not_lt_of_ge hi ((knots i).mp ⟨Corner.point_pos _ i,he.le⟩)

#print axioms knots
#print axioms four_knot

end
end VortexM2.Pole
