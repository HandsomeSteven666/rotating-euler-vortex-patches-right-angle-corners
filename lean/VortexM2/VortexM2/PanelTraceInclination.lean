import VortexM2.PanelTraceLocalSlope

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

theorem Arc.real_im (h : Arc a x d) (hg : Bridge.Frame (Hol.source A) F M) :
    (inclination A a x d).im = 0 := by
  rw [inclination,point_real,Atlas.graph_real hg h.angle,even_graph hg h.interior,
    Complex.sub_im,Complex.ofReal_im,Complex.ofReal_im,sub_zero]

theorem Arc.small_im (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hs : |centerPoint a x d-d| < disk d/4)
    (hz : ‖Z-d‖ ≤ tube d) : |(inclination A a x Z).im| ≤ |centerPoint a x d-d|/3 := by
  let gap := |centerPoint a x d-d|
  have hp := h.angle.1
  have hv := ap_pos d
  have hδ := disk_pos hp
  have hg' : 0 < gap := h.gap_pos
  have hq (W : ℂ) (hw : W ∈ ball (d:ℂ) (disk d/2)) : ‖W-d‖ < disk d/2 := by
    rwa [mem_ball,dist_eq_norm] at hw
  have hdif : DifferentiableOn ℂ (inclination A a x) (ball (d:ℂ) (disk d/2)) :=
    fun W hw => (h.small ht hg hs (hq W hw)).1.differentiableAt.differentiableWithinAt
  have h0 := (h.small ht hg hs (hq d (mem_ball_self (half_pos hδ)))).2
  have hb : MapsTo (inclination A a x) (ball (d:ℂ) (disk d/2))
      (ball (inclination A a x d) (5*aperture d*gap)) := by
    intro W hw
    rw [mem_ball,dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    change ‖_‖ + ‖_‖ < 5*aperture d*|centerPoint a x d-d|
    linarith only [h0,(h.small ht hg hs (hq W hw)).2,mul_pos hv h.gap_pos]
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdif hb
    (show Z ∈ ball (d:ℂ) (disk d/2) by
      rw [mem_ball,dist_eq_norm];linarith only [hz,tube_le hp,hδ])
  rw [dist_eq_norm,dist_eq_norm] at he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im,h.real_im hg,sub_zero] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
  rw [tube_scale]
  calc
    _ = 10*gap/32 := by field_simp;ring
    _ ≤ gap/3 := by linarith only [hg']

theorem Arc.im_bound (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hz : ‖Z-d‖ ≤ tube d) :
    |(inclination A a x Z).im| ≤ 52*‖Z-d‖ := by
  have he := (upper_graph ht hg h.angle (hz.trans_lt (tube_small h.angle.1))).2.2
  have hu := (h.moving ht hg hz).2.2
  rw [inclination,Complex.sub_im]
  exact (abs_sub _ _).trans (by linarith only [he,hu])

end
end VortexM2.PanelTrace
