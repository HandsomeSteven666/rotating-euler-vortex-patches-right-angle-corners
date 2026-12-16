import VortexM2.PanelTraceTube

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem upper_graph (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hs : s ∈ Ioc 0 Real.pi) (hz : ‖Z-s‖ < s/128) :
    AnalyticAt ℂ (Atlas.graph A) Z ∧ ‖Atlas.graph A Z‖ ≤ 4 ∧
      |(Atlas.graph A Z).im| ≤ 26*‖Z-s‖ := by
  have hh := hz.trans_le (div_le_div_of_nonneg_left hs.1.le (ap_pos s) (aperture_range s).2)
  have hr := local_region hs hh.le
  refine ⟨Atlas.graph_holo A hr,(Atlas.level ht hg hr).top,?_⟩
  have hi := (Complex.abs_im_le_norm _).trans (graph_lip ht hg hs hh)
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith only [(aperture_range s).2])
    (norm_nonneg _))

theorem surface (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hs : s ∈ Ioo 0 (2*Real.pi)) (hz : ‖Z-s‖ < s/128)
    (hu : ‖Z-s‖ < (2*Real.pi-s)/128) :
    AnalyticAt ℂ (Atlas.graph A) Z ∧ ‖Atlas.graph A Z‖ ≤ 4 ∧
      |(Atlas.graph A Z).im| ≤ 26*‖Z-s‖ := by
  rcases le_total s Real.pi with hl|hl
  · exact upper_graph ht hg ⟨hs.1,hl⟩ hz
  have hs' : 2*Real.pi-s ∈ Ioc 0 Real.pi := ⟨sub_pos.mpr hs.2,by linarith only [hl]⟩
  have he : ‖2*(Real.pi:ℂ)-Z-((2*Real.pi-s:ℝ):ℂ)‖ = ‖Z-s‖ := by
    push_cast
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  have hh := upper_graph ht hg hs' (he.trans_lt hu)
  have ha : AnalyticAt ℂ (fun W => Atlas.graph A (2*(Real.pi:ℂ)-W)) Z :=
    hh.1.comp (f:=fun W : ℂ => 2*(Real.pi:ℂ)-W) (analyticAt_const.sub analyticAt_id)
  simp only [graph_mirror,he] at ha hh
  exact ⟨ha,hh.2⟩

theorem Arc.moving (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hz : ‖Z-d‖ ≤ tube d) :
    AnalyticAt ℂ (Atlas.graph A) (point a x Z) ∧ ‖Atlas.graph A (point a x Z)‖ ≤ 4 ∧
      |(Atlas.graph A (point a x Z)).im| ≤ 26*‖Z-d‖ := by
  have he : ‖point a x Z-centerPoint a x d‖ < d*x/128 := by
    rw [point_move a x d Z h.openUnit.1.le]
    linarith only [mul_lt_mul_of_pos_right (hz.trans_lt (tube_small h.angle.1)) h.openUnit.1]
  have hh := surface ht hg h.interior
    (he.trans_le (div_le_div_of_nonneg_right h.depth.1 (by norm_num)))
    (he.trans_le (div_le_div_of_nonneg_right h.depth.2 (by norm_num)))
  exact ⟨hh.1,hh.2.1,hh.2.2.trans
    (mul_le_mul_of_nonneg_left (disk_move h.openUnit le_rfl) (by norm_num))⟩

end
end VortexM2.PanelTrace
