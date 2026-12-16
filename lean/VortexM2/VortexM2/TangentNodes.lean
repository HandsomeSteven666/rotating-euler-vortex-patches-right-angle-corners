import VortexM2.TangentDensity
import VortexM2.WingNodes

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

open PanelTrace RootGrid
open VortexM2.Lens (schedule size edge)
theorem after_78 (hl : 78 ≤ L) : Limit.angle L ≤ 1/2^108 := by
  have hp : 4*2^108 ≤ Real.exp (L-1) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 77 ≤ L-1 by linarith only [hl]))
    rw [show (77:ℝ) = (77:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 77)
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp,Real.pi_lt_d2]

theorem scaled_nodes (hi : 1010 ≤ i) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) :
    density m F (Wing.angle m i j) = planar F (Wing.angle m i j) := by
  have ha := (locate_range (a:=schedule.edge i) (schedule.step i)
    (node_mem (VortexM2.Lens.count m i) j)).1
  have hb := (show 78 ≤ edge 1010 by norm_num [edge]).trans
    ((VortexM2.Lens.edge_mono hi).trans ha)
  rw [Wing.angle,density,if_pos (after_78 hb)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem reduced :
    VortexM2.Lens.size 2 schedule.count - VortexM2.Lens.size 2 1010 = 121090 ∧
    VortexM2.Lens.size 3 schedule.count - VortexM2.Lens.size 3 1010 = 117592 := by decide +kernel

end
end VortexM2.Tangent
