import VortexM2.DiskEllipse

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

def Control (P : ℝ → ℝ) : Prop := ∀ z ∈ Flat.chart, ∀ u ∈ span, u ≠ 1 →
  |mellinQ P z - 1| ≤ 1/40 ∧ |Flat.profile P z u - 1| ≤ 1/40 ∧
  |(u*Flat.profile P z u - mellinQ P z)/(u-1) - 1| ≤ 1/25

theorem control (ht : audit A = true) : Control (centerPolynomial (Density.decode A)) := by
  intro z hz u hu hn
  have hh := of_real (Ioc_subset_Icc_self hz)
  refine ⟨?_,?_,real_ratio ht hu hn hz⟩
  · have he := q_error ht (in_region hh)
    rw [q_real] at he
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    exact he
  have he := sample_le ht hu hh
  rw [sample_real] at he
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact he

theorem control2 : Control P2 := by simpa only [Density.original2] using control audit2
theorem control3 : Control P3 := by simpa only [Density.original3] using control audit3

def Ellipse (A : Poly) : Prop := ∀ u ∈ span, u ≠ 1 →
  AnalyticOnNhd ℂ (fun t => q A (chart t)) unitAnnulus ∧
  AnalyticOnNhd ℂ (fun t => sample A u (chart t)) unitAnnulus ∧
  AnalyticOnNhd ℂ (fun t => ratio A u (chart t)) unitAnnulus ∧
  ∀ t ∈ unitAnnulus, ‖q A (chart t)-1‖ ≤ 1/40 ∧
    ‖sample A u (chart t)-1‖ ≤ 1/40 ∧ ‖ratio A u (chart t)-1‖ ≤ 1/25

theorem analytic (ht : audit A = true) : Ellipse A := by
  intro u hu hn
  refine ⟨fun t hh => (q_holo _ _).comp (chart_holo hh),
    fun t hh => (sample_holo A hu (ellipse hh)).comp (chart_holo hh),
    fun t hh => (ratio_holo A hu hn (ellipse hh)).comp (chart_holo hh),?_⟩
  intro t hh
  have hz := ellipse hh
  exact ⟨q_error ht (in_region hz),sample_le ht hu hz,ratio_bound ht hu hn hz⟩

theorem ellipse2 : Ellipse Density.a2 := analytic audit2
theorem ellipse3 : Ellipse Density.a3 := analytic audit3

end
end VortexM2.Disk
