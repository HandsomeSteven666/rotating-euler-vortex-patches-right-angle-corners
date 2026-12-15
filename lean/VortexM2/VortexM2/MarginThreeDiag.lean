import VortexM2.MarginThreeToll
import VortexM2.MarginDefect
import VortexM2.SoloRows

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Low

abbrev Center := LongArc.Exterior 3 c3 (1/27) (24/100000000000)
abbrev Est := Estimates 3 c3 (1/27) (24/100000000000) 330

theorem estimates (h : Center) : Est := by
  have hm : Motion.Center 3 c3 (1/27) (24/100000000000) := by
    refine ⟨?_,h.residual⟩
    intro d hd
    rcases le_or_gt d (1/100) with hl|hu
    · exact (le_trans (by norm_num : (1:ℝ)/27 ≤ 88/1000)
        (LongArc.lower3 ⟨hd.1,hl⟩)).trans (le_abs_self _)
    exact h.lower d ⟨hu,hd.2⟩
  exact hm.full (by decide) c3_sum (by norm_num) (by constructor <;> norm_num) le_rfl

def T3' (e : Est) : Op :=
  Low.T (m := 3) (c := c3) (a := 1/27) (Y := 24/100000000000)
    (C := 330) (by decide) c3_sum (by norm_num) e

theorem regular3 (e : Est) : Regular 3 Solo.F := by
  intro d hd
  have ha : 0 < |Low.diag 3 Solo.F d| := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/27)
    (Low.Estimates.lower e ⟨d,hd.1.le,hd.2⟩)
  change d * Solo.B d ≠ 0
  rw [Solo.B_eq (show d ∈ Icc 0 Real.pi from ⟨hd.1.le,hd.2⟩)]
  exact mul_ne_zero (mul_ne_zero (by positivity) (Low.den_pos hd).ne') (abs_pos.mp ha)

end
end VortexM2.Margin
