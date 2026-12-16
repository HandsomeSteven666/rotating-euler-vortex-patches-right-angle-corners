import VortexM2.PanelTraceAveraging

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem graph_meas (A : Wall.Poly) : Measurable (Atlas.graph A) := by
  have hq : Measurable (Disk.q A) := (show Continuous (Disk.q A) from
    continuous_iff_continuousAt.mpr fun Z => (Disk.q_holo A Z).continuousAt).measurable
  have hz : Measurable complexCenterZ := by
    unfold complexCenterZ complexCenterArg complexCenterA
    fun_prop
  exact (show Measurable complexCenterA by unfold complexCenterA;fun_prop).mul (hq.comp hz)

theorem field_meas (A : Wall.Poly) (m : ℕ) (a : ℝ) (Z : ℂ) : Measurable (field A m a Z) := by
  have hp : Measurable (fun x => point a x Z) := by unfold point;fun_prop
  have hg : Measurable (fun x => Atlas.graph A (point a x Z)) := (graph_meas A).comp hp
  unfold field
  apply Finset.measurable_sum
  intro k _
  have hd : Measurable (fun x => direction A m k a x Z) := by
    unfold direction turn inclination
    fun_prop
  unfold ray kernel
  fun_prop

open Metric
open scoped Topology
variable {K : ℂ → ℝ → ℂ} {μ : Measure ℝ} {B R : ℝ}

theorem average_holo [IsFiniteMeasure μ] (hc : ∀ W, Measurable (K W))
    (hp : 0 < B)
    (hf : ∀ᵐ x ∂μ, ∀ W ∈ ball Z R, AnalyticAt ℂ (fun V => K V x) W ∧ ‖K W x‖ ≤ B)
    (hu : U ∈ ball Z R) : AnalyticAt ℂ (fun W => ∫ x, K W x ∂μ) U := by
  have hd : DifferentiableOn ℂ (fun W => ∫ x, K W x ∂μ) (ball Z R) := by
    intro W hw
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hw)
    exact (average_diff (μ:=μ) hc hr hp
      (hf.mono fun _ hx V hv => hx V (hr' hv))).differentiableWithinAt
  exact hd.analyticAt (isOpen_ball.mem_nhds hu)

end
end VortexM2.PanelTrace
