import VortexM2.ProbeReduction

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Barrier

/-- The positive flag keeps the logarithmic singularity at the cap. -/
def price (flag : Bool) (y : ℝ) := roof-level + Real.log (Real.cosh (y-level)) -
  (if flag then Real.log (kernelN 0 (roof-y)) else roof-y-Real.log 2) -
  shift * kernelU Real.pi y

def value (flag : Bool) (y : ℝ) := weight 7 y * price flag y

def derivPrice (flag : Bool) (y : ℝ) := Real.sinh (y-level) / Real.cosh (y-level) +
  (if flag then kernelU 0 (roof-y) - 1 else 1) - shift / kernelN Real.pi y

theorem d_price (flag : Bool) (hy : y < roof) :
    HasDerivAt (price flag) (derivPrice flag y) y := by
  have ha := (((Real.hasDerivAt_cosh (y-level)).log (Real.cosh_pos _).ne').comp y
    ((hasDerivAt_id' y).sub_const level)).const_add (roof-level)
  have hc := (kernelU_deriv_source Real.pi y (Npi y).ne').const_mul shift
  rw [Uy] at hc
  cases flag
  · convert (ha.sub (((hasDerivAt_id' y).const_sub roof).sub_const (Real.log 2))).sub hc using 1
    simp only [derivPrice,Bool.false_eq_true,if_false]
    ring
  have hb := (((Real.hasDerivAt_cosh (roof-y)).sub_const (Real.cos 0)).log
    (Nzero hy).ne').comp y ((hasDerivAt_id' y).const_sub roof)
  convert (ha.sub hb).sub hc using 1
  simp only [derivPrice,if_true,kernelU,kernelN]
  ring

theorem increasing (flag : Bool) : MonotoneOn (derivPrice flag) (Ico 0 roof) := by
  have hu : MonotoneOn (fun x => kernelU 0 (roof-x)) (Ico 0 roof) := by
    have h (x : ℝ) (hx : x ∈ Ico 0 roof) :=
      (kernelU_deriv_source 0 (roof-x) (Nzero hx.2).ne').comp x ((hasDerivAt_id' x).const_sub roof)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    intro x _
    have hn : kernelUy 0 (roof-x) ≤ 0 := by
      rw [kernelUy,Real.cos_zero,mul_one]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.one_le_cosh _)) (sq_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos hn (by norm_num)
  intro x hx y hy hxy
  have h₁ : Real.sinh (x-level)/Real.cosh (x-level) ≤
      Real.sinh (y-level)/Real.cosh (y-level) := by
    rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have h := Real.sinh_nonneg_iff.mpr (show 0 ≤ y-level-(x-level) by linarith)
    rw [Real.sinh_sub] at h
    linarith only [h]
  refine sub_le_sub (add_le_add h₁ ?_) (div_le_div_of_nonneg_left
    ((by norm_num : (0:ℝ) ≤ 1195/1000).trans shifts.1) (Npi x) ?_)
  · cases flag
    · exact le_rfl
    exact sub_le_sub_right (hu hx hy hxy) _
  change kernelN Real.pi x ≤ kernelN Real.pi y
  unfold kernelN
  refine sub_le_sub_right (Real.cosh_le_cosh.mpr ?_) _
  rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact hxy

theorem convex (flag : Bool) : ConvexOn ℝ (Ico 0 roof) (price flag) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
    (fun _ hy => (d_price flag hy.2).continuousAt.continuousWithinAt)
    (fun _ hy => (d_price flag (interior_subset hy).2).differentiableAt.differentiableWithinAt)
  intro u hu v hv huv
  rw [(d_price flag (interior_subset hu).2).deriv,(d_price flag (interior_subset hv).2).deriv]
  exact increasing flag (interior_subset hu) (interior_subset hv) huv

end
end VortexM2.Probe
