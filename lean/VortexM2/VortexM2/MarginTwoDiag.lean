import VortexM2.MarginTwoToll
import VortexM2.GramTwoCap
import VortexM2.MarginDefect

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

def Floor2 : Prop := ∀ d ∈ Ioc (1/100) Real.pi, 1/128 ≤ Low.diag 2 old d

theorem lower2 (h : Floor2) (x : PhaseInterval) : 1/128 ≤ oldCenter_multiplierMap x := by
  have he : oldCenter_multiplierMap x = Low.diag 2 old x := by
    change continuousNormalizedMultiplier old x = _
    rw [continuousNormalizedMultiplier,Low.diag,boundary_two]
  rw [he]
  rcases x.2.1.eq_or_lt with hs|hs
  · rw [Low.diag,if_pos hs.symm]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d2])
  rcases le_or_gt (x:ℝ) (1/100) with hx|hx
  · exact le_trans (by norm_num : (1:ℝ)/128 ≤ 1/40) (Ceiling.local_diag ⟨hs,hx⟩).1
  exact h x ⟨hx,x.2.2⟩

theorem regular2 (h : Floor2) : Regular 2 old := by
  intro s hs
  have hp : 0 < continuousNormalizedMultiplier old s :=
    (show (0:ℝ) < 1/128 by norm_num).trans_le (lower2 h ⟨s,hs.1.le,hs.2⟩)
  change s * Dozen.B s ≠ 0
  rw [Dozen.B_eq (show s ∈ Icc 0 Real.pi from ⟨hs.1.le,hs.2⟩)]
  exact mul_ne_zero (mul_ne_zero (by positivity) (Low.den_pos hs).ne') hp.ne'

def E2 (h : Floor2) : Op :=
  oldCenter_diagInv (show (0:ℝ)<1/128 by norm_num) (lower2 h)

def T2 (h : Floor2) : Op := (E2 h).comp oldCenter_sourceGraphOperator

theorem eval_two (h : Floor2) (f : WeightedBanach) (x : PhaseInterval) :
    (T2 h f).1 x = pair (physical 2 old x) f := by
  rw [← raw_two]
  change -(oldCenter_multiplierMap x)⁻¹ * (oldCenter_sourceGraphOperator f).1 x = _
  rw [oldCenter_sourceGraphOperator_apply,Slice.raw]

end
end VortexM2.Margin
