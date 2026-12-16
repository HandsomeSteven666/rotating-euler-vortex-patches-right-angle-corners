import VortexM2.PanelTraceWindow
import VortexM2.BoundaryLogAnalyticDensity

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Bridge Atlas

structure Radius (s ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ s/8
  tight : s ≤ 1/32 ∨ ρ ≤ s/100

theorem Radius.control (h : Radius s ρ) (hs : s ∈ Ioc 0 Real.pi) (hz : ‖z-s‖ ≤ ρ) :
    complexCenterArg z ∈ Complex.slitPlane ∧ divisor z ≠ 0 ∧
      ‖complexCenterZ z-centerZ s‖ ≤ 1/96 := by
  rcases h.tight with hl|hl
  · obtain ⟨hh,he⟩ := log_close hs (r:=1/8) (by constructor <;> norm_num)
      (by rw [one_div,inv_mul_eq_div];exact hz.trans h.small)
    exact ⟨hh,invert hs (PanelTrace.ell_four hs hl) (by norm_num) (by norm_num) he⟩
  obtain ⟨hh,he⟩ := log_close hs (r:=1/100) (by constructor <;> norm_num)
    (by rw [one_div,inv_mul_eq_div];exact hz.trans hl)
  exact ⟨hh,invert hs (ell_low hs) (by norm_num) (by norm_num) he⟩

theorem Radius.holo (h : Radius s ρ) (hs : s ∈ Ioc 0 Real.pi) (hz : ‖z-s‖ ≤ ρ)
    (A : Wall.Poly) : AnalyticAt ℂ (Atlas.graph A) z := by
  have hc := h.control hs hz
  have ha : AnalyticAt ℂ complexCenterA z := by
    unfold complexCenterA
    simp only [div_eq_mul_inv]
    exact analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  have hb : AnalyticAt ℂ complexCenterArg z := by
    unfold complexCenterArg
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.mul ha).mul analyticAt_const
  have hz : AnalyticAt ℂ complexCenterZ z :=
    (analyticAt_const.sub ((analyticAt_clog hc.1).comp hb)).inv hc.2.1
  exact ha.mul ((Disk.q_holo A _).comp hz)

theorem Radius.gap (h : Radius s ρ) (hs : s ∈ Ioc 0 Real.pi) (hz : ‖z-s‖ ≤ ρ)
    (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M) :
    ‖Atlas.graph A z - F s‖ ≤ 2*ρ+s/24 := by
  have hw := h.control hs hz
  obtain ⟨hu,hv⟩ := Atlas.control ht _ (zmem hs) _ hw.2.2
  have hc := hs.1
  have ha : ‖complexCenterA z-centerA s‖ ≤ ρ := by
    have he := hz
    have hh := a_bound hs (he.trans (by linarith only [hc,h.small]))
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (fac_bounds hs).2).trans he)
  have hb : ‖(centerA s:ℂ)‖ ≤ s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (base_bounds hs).1]
    exact (base_bounds hs).2
  rw [hg.graph s hs,Complex.ofReal_mul,Hol.source,← Disk.q_real,graph,
    show complexCenterA z*Disk.q A (complexCenterZ z)-centerA s*Disk.q A (centerZ s) =
      (complexCenterA z-centerA s)*Disk.q A (complexCenterZ z) +
      centerA s*(Disk.q A (complexCenterZ z)-Disk.q A (centerZ s)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have he : ‖Disk.q A (complexCenterZ z)-Disk.q A (centerZ s)‖ ≤ 1/24 := by
    linarith only [hv,hw.2.2]
  exact (add_le_add (mul_le_mul ha hu (norm_nonneg _) h.pos.le)
    (mul_le_mul hb he (norm_nonneg _) hc.le)).trans_eq (by ring)

end
end VortexM2.Reach
