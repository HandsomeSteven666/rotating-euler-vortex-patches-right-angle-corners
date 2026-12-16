import VortexM2.PanelTraceSurface

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

theorem in_disk (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ < disk d / 2)
    (hw : ‖X-Z‖ < disk d / 2) : Atlas.Region d X := by
  refine local_region hd ((norm_sub_le_norm_sub_add_norm_sub X Z d).trans ?_)
  change _ ≤ disk d
  linarith only [hz,hw]

theorem local_slope (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ < disk d / 2) (hw : ‖X-Z‖ < disk d / 2) :
    ‖Atlas.graph A X - Atlas.graph A Z‖ ≤ aperture d * ‖X-Z‖ := by
  have hc (W : ℂ) (h : W ∈ ball Z (disk d/2)) : Atlas.Region d W := by
    rw [mem_ball,dist_eq_norm] at h
    exact in_disk hd hz h
  have hdif : DifferentiableOn ℂ (Atlas.graph A) (ball Z (disk d/2)) :=
    fun W h => (Atlas.graph_holo A (hc W h)).differentiableAt.differentiableWithinAt
  have h0 := Atlas.graph_close ht hg (hc Z (mem_ball_self (half_pos (disk_pos hd.1))))
  have hb : MapsTo (Atlas.graph A) (ball Z (disk d/2)) (ball (Atlas.graph A Z) (d/2)) := by
    intro W hw'
    rw [mem_ball,dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F d:ℂ) _).trans_lt ?_
    rw [norm_sub_rev (F d:ℂ)]
    linarith only [hd.1,h0,Atlas.graph_close ht hg (hc W hw')]
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdif hb
    (show X ∈ ball Z (disk d/2) by rwa [mem_ball,dist_eq_norm])
  have hp := hd.1
  have ha := ap_pos d
  rwa [dist_eq_norm,dist_eq_norm,show d/2/(disk d/2) = aperture d by
    unfold disk;field_simp;ring] at he

def inclination (A : Wall.Poly) (a x : ℝ) (Z : ℂ) :=
  Atlas.graph A Z - Atlas.graph A (point a x Z)

theorem Arc.small (h : Arc a x d) (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hs : |centerPoint a x d-d| < disk d/4) (hz : ‖Z-d‖ < disk d/2) :
    AnalyticAt ℂ (inclination A a x) Z ∧
      ‖inclination A a x Z‖ ≤ 2*aperture d*|centerPoint a x d-d| := by
  have hw := difference_close h hz
  have hd := h.angle
  have hr : ‖point a x Z-Z‖ < disk d/2 := by linarith only [hw,hs]
  have ha := Atlas.graph_holo A (in_disk hd hz hr)
  have hb := Atlas.graph_holo A (local_region hd (show ‖Z-d‖ ≤ disk d by
    linarith only [hz,disk_pos hd.1]))
  refine ⟨hb.sub (ha.comp (f:=point a x)
    (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add analyticAt_const)),?_⟩
  rw [inclination,norm_sub_rev]
  exact (local_slope ht hg hd hz hr).trans
    ((mul_le_mul_of_nonneg_left hw (ap_pos d).le).trans_eq (by ring))

end
end VortexM2.PanelTrace
