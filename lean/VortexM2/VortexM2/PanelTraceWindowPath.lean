import VortexM2.PanelTraceReflectSlope

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

theorem axis_im (he : (Atlas.graph A s).im = 0)
    (hf : ∀ X : ℂ, ‖X-s‖ ≤ ‖Z-s‖ → Velocity A X) :
    |(Atlas.graph A Z).im| ≤ 6*‖Z-s‖ := by
  have hc (X : ℂ) (hx : X ∈ closedBall (s:ℂ) ‖Z-s‖) : Velocity A X :=
    hf X (by rwa [mem_closedBall,dist_eq_norm] at hx)
  have hh := (convex_closedBall (s:ℂ) ‖Z-s‖).norm_image_sub_le_of_norm_deriv_le
    (f:=Atlas.graph A) (fun X h => (hc X h).holo.differentiableAt) (fun X h => (hc X h).speed)
    (mem_closedBall_self (norm_nonneg _))
    (show Z ∈ closedBall (s:ℂ) ‖Z-s‖ by rw [mem_closedBall,dist_eq_norm])
  have hu := (Complex.abs_im_le_norm _).trans hh
  rwa [Complex.sub_im,he,sub_zero] at hu

variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hg

theorem anchor (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ ≤ window d) :
    Velocity A Z ∧ |(Atlas.graph A Z).im| ≤ 6*‖Z-d‖ := by
  have hf (X : ℂ) (hx : ‖X-d‖ ≤ ‖Z-d‖) : Velocity A X :=
    velocity_upper ht hb hg hd hd (hx.trans hz) (hx.trans hz)
  exact ⟨hf Z le_rfl,axis_im (by rw [Atlas.graph_real hg hd,Complex.ofReal_im]) hf⟩

theorem Arc.path (h : Arc a x d) (hz : ‖Z-d‖ ≤ window d) :
    Velocity A (point a x Z) ∧ |(Atlas.graph A (point a x Z)).im| ≤ 6*‖Z-d‖ := by
  have hw := disk_move (a:=a) h.openUnit (le_refl ‖Z-d‖)
  have hu (s : ℝ) (hs : d*x ≤ s) : ‖point a x Z-centerPoint a x d‖ ≤ breadth d s := by
    rw [point_move a x d Z h.openUnit.1.le]
    have he := mul_le_mul_of_nonneg_right hz h.openUnit.1.le
    unfold window at he
    unfold breadth
    by_cases hh : d ≤ 1/512
    · rw [if_pos hh] at he ⊢
      linarith only [hs,he]
    rw [if_neg hh] at he ⊢
    linarith only [hs,he]
  have hf (X : ℂ) (hx : ‖X-centerPoint a x d‖ ≤ ‖point a x Z-centerPoint a x d‖) :
      Velocity A X :=
    full_velocity ht hb hg h.angle h.interior (hx.trans (hw.trans hz))
      (hx.trans (hu _ h.depth.1)) (hx.trans (hu _ h.depth.2))
  refine ⟨hf _ le_rfl, (axis_im ?_ hf).trans (mul_le_mul_of_nonneg_left hw (by norm_num))⟩
  rw [even_graph hg h.interior,Complex.ofReal_im]

end
end VortexM2.PanelTrace
