import VortexM2.PanelTraceField

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric
open scoped Topology

variable {K : ℂ → ℝ → ℂ} {μ : Measure ℝ} {B R : ℝ}

theorem partial_meas (hc : ∀ W, Measurable (K W))
    (hh : ∀ᵐ x ∂μ, DifferentiableAt ℂ (fun W => K W x) Z) :
    AEStronglyMeasurable (fun x => deriv (fun W => K W x) Z) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
    (f:=fun T x => T⁻¹ • (K (Z+T) x - K Z x))
  · intro T
    exact ((hc (Z+T)).sub (hc Z)).aestronglyMeasurable.const_smul T⁻¹
  filter_upwards [hh] with x hx
  exact (hasDerivAt_iff_tendsto_slope_zero (f:=fun W => K W x) (x:=Z)).mp hx.hasDerivAt

theorem derivative_bound {f : ℂ → ℂ} (hr : 0 < R) (hp : 0 < B)
    (hf : ∀ W ∈ ball Z R, AnalyticAt ℂ f W ∧ ‖f W‖ ≤ B)
    (hu : U ∈ ball Z (R/2)) :
    ‖deriv f U‖ ≤ 3*B/(R/2) := by
  have hsub : ball U (R/2) ⊆ ball Z R := by
    intro W hw
    rw [mem_ball] at hu hw ⊢
    exact (dist_triangle W U Z).trans_lt (by linarith only [hu,hw])
  have hi := hf U (hsub (mem_ball_self (half_pos hr)))
  apply Complex.norm_deriv_le_div_of_mapsTo_ball _ _ (half_pos hr)
  · exact fun W hw => (hf W (hsub hw)).1.differentiableAt.differentiableWithinAt
  intro W hw
  rw [mem_ball,dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt (by linarith only [hi.2,(hf W (hsub hw)).2,hp])

theorem average_diff [IsFiniteMeasure μ] (hc : ∀ W, Measurable (K W))
    (hr : 0 < R) (hp : 0 < B)
    (hf : ∀ᵐ x ∂μ, ∀ W ∈ ball Z R, AnalyticAt ℂ (fun V => K V x) W ∧ ‖K W x‖ ≤ B) :
    DifferentiableAt ℂ (fun W => ∫ x, K W x ∂μ) Z := by
  have hz := mem_ball_self (x:=Z) hr
  have hi : Integrable (K Z) μ := (integrable_const B).mono'
    (hc Z).aestronglyMeasurable (hf.mono fun _ hx => (hx Z hz).2)
  have hm := partial_meas hc (μ:=μ) (Z:=Z) (hf.mono fun _ hx => (hx Z hz).1.differentiableAt)
  have ha := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=K)
    (F':=fun W x => deriv (fun V => K V x) W)
    (bound:=fun _ => 3*B/(R/2)) (half_pos hr)
    (Eventually.of_forall fun W => (hc W).aestronglyMeasurable) hi hm
    (hf.mono fun x hx W hw => derivative_bound hr hp hx hw) (integrable_const _)
    (hf.mono fun x hx W hw => (hx W (ball_subset_ball (by linarith only [hr] : R/2 ≤ R) hw)).1.differentiableAt.hasDerivAt)
  exact ha.2.differentiableAt

end
end VortexM2.PanelTrace
