import VortexM2.PanelTraceVelocity

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem Velocity.mirror (h : Velocity A (2*(Real.pi:ℂ)-Z)) : Velocity A Z := by
  have ha := h.holo.comp (f:=fun W : ℂ => 2*(Real.pi:ℂ)-W)
    (analyticAt_const.sub analyticAt_id)
  have he := h.holo.differentiableAt.hasDerivAt.comp Z
    ((hasDerivAt_const Z (2*(Real.pi:ℂ))).sub (hasDerivAt_id Z))
  have eq : Atlas.graph A ∘ (fun W : ℂ => 2*(Real.pi:ℂ)-W) = Atlas.graph A :=
    funext (graph_mirror A)
  have hd := he.deriv
  have ht := h.top
  simp only [eq,sub_eq_add_neg,zero_add,mul_neg,mul_one] at hd
  simp only [Function.comp_def,graph_mirror] at ha
  rw [graph_mirror] at ht
  refine ⟨ha,ht,?_,?_⟩
  · rw [hd,norm_neg];exact h.speed
  rw [hd,Complex.neg_im,abs_neg];exact h.drift

def breadth (d s : ℝ) := if d ≤ 1/512 then s/16 else s/200

theorem full_velocity (ht : Atlas.test A = true) (hb : bends A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioo 0 (2*Real.pi)) (hw : ‖Z-s‖ ≤ window d)
    (hq : ‖Z-s‖ ≤ breadth d s) (hr : ‖Z-s‖ ≤ breadth d (2*Real.pi-s)) : Velocity A Z := by
  rcases le_total s Real.pi with hl|hl
  · exact velocity_upper ht hb hg hd ⟨hs.1,hl⟩ hw hq
  have he : ‖2*(Real.pi:ℂ)-Z-((2*Real.pi-s:ℝ):ℂ)‖ = ‖Z-s‖ := by
    push_cast
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  exact (velocity_upper ht hb hg hd ⟨sub_pos.mpr hs.2,by linarith only [hl]⟩
    (he.trans_le hw) (he.trans_le hr)).mirror

end
end VortexM2.PanelTrace
