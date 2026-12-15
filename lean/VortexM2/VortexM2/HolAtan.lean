import VortexM2.HolSector

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def top (X : ℂ) := 1+X*Complex.I
def bot (X : ℂ) := 1-X*Complex.I

theorem pair (X : ℂ) : top X*bot X = 1+X^2 := by
  rw [top,bot,← sq_sub_sq,mul_pow,Complex.I_sq]
  ring

theorem nonzero (hx : wedge X) : top X ≠ 0 ∧ bot X ≠ 0 := by
  have he : top X*bot X ≠ 0 := by
    rw [pair]
    exact norm_pos_iff.mp (zero_lt_one.trans_le hx.one)
  exact mul_ne_zero_iff.mp he

theorem branch (hx : wedge X) : top X / bot X ∈ Complex.slitPlane := by
  by_cases hz : X.re = 0
  · rw [hx.re_zero hz]
    simp [top,bot]
  have hn := (Complex.normSq_pos.mpr (nonzero hx).2).ne'
  have he : (top X / bot X).im = 2*X.re / Complex.normSq (bot X) := by
    rw [Complex.div_im,← sub_div]
    congr 1
    simp [top,bot,Complex.mul_re,Complex.mul_im]
    ring
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (he ▸ div_ne_zero (mul_ne_zero two_ne_zero hz) hn))

theorem atan_holo (hx : wedge X) : AnalyticAt ℂ Complex.arctan X := by
  have ht : AnalyticAt ℂ top X := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hb : AnalyticAt ℂ bot X := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact analyticAt_const.mul ((analyticAt_clog (branch hx)).comp (f:=fun z => top z / bot z)
    (ht.div hb (nonzero hx).2))

end
end VortexM2.Hol
