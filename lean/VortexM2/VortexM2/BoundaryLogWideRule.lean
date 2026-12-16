import VortexM2.BoundaryLogRingRule
import VortexM2.BoundaryLogRingDisc

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open FarQuad (rule)
variable {f : ℂ → ℂ}

theorem extended_gauss (hr : 2 ≤ R) (hf : ∀ T, region R T → AnalyticAt ℂ f T)
    (hb : ∀ T, region R T → ‖f T‖ ≤ b) :
    |(∫ t in (1:ℝ)..2, (f t).re) - rule (fun t => (f t).re)| ≤ (8/R^64)*b := by
  let g := fun z : ℂ => f ((3+z)/2)
  have he : joukowskiPull g = fun T => f ((3+(T+T⁻¹)/2)/2) := rfl
  have hp : AnalyticOnNhd ℂ (joukowskiPull g) (ringDomain R) := by
    rw [he]
    intro T hT
    have ht : T ≠ 0 := norm_pos_iff.mp ((one_div_pos.mpr (show 0 < R by linarith only [hr])).trans_le (ring_iff.mp hT).1)
    have hi : AnalyticAt ℂ (fun X : ℂ => (X+X⁻¹)/2) T :=
      (analyticAt_id.add (analyticAt_id.inv ht)).div analyticAt_const two_ne_zero
    exact (hf _ (in_region hr hT)).comp (f:=fun X : ℂ => (3+(X+X⁻¹)/2)/2)
      ((analyticAt_const.add hi).div analyticAt_const two_ne_zero)
  have hq : ∀ T ∈ (ringDomain R), ‖joukowskiPull g T‖ ≤ b :=
    fun _ hT => hb _ (in_region hr hT)
  have heq (s : ℝ) : g ((2*s-1:ℝ):ℂ) = f ((1+s:ℝ):ℂ) := by
    unfold g
    push_cast
    congr 1
    ring
  have hj : IntervalIntegrable (fun s : ℝ => (g ((2*s-1:ℝ):ℂ)).re) volume 0 1 := by
    simp_rw [heq]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hi := (hf _ (in_real hr (show 1+s ∈ Icc (1:ℝ) 2 from
      ⟨by linarith only [hs.1],by linarith only [hs.2]⟩))).continuousAt
    have hl : ContinuousAt (fun x : ℝ => ((1+x:ℝ):ℂ)) s := by fun_prop
    have h0 : ContinuousAt (fun y : ℝ => f ((1+y:ℝ):ℂ)) s :=
      hi.comp (f:=fun y : ℝ => ((1+y:ℝ):ℂ)) hl
    exact (Complex.continuous_re.continuousAt.comp (f:=fun y : ℝ => f ((1+y:ℝ):ℂ)) h0).continuousWithinAt
  have hh := annular_gauss hr hp hq hj
  simp_rw [heq] at hh
  rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => (f t).re) 1,add_zero,
    show (1:ℝ)+1=2 by norm_num] at hh
  exact hh

end
end VortexM2.BoundaryLog
