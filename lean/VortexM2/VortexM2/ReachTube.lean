import VortexM2.ReachRadius

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Metric

def Allowed (d s r : ℝ) : Prop :=
  (s ≤ 1/32 ∧ 8*r ≤ room d s) ∨ (100*r ≤ s ∧ 16*r ≤ room d s)

structure Tube (d s : ℝ) (z : ℂ) : Prop where
  site : Retained d s
  dist : Allowed d s ‖z-s‖

theorem Allowed.mono (h : Allowed d s r) (he : t ≤ r) : Allowed d s t := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨ha,by linarith only [he,hb]⟩
  exact Or.inr ⟨by linarith only [he,ha],by linarith only [he,hb]⟩

theorem Tube.near (h : Tube d s z) : ‖z-s‖ ≤ s/8 := by
  have hl : room d s ≤ s := min_le_left _ _
  rcases h.dist with ⟨_,he⟩|⟨_,he⟩ <;> linarith only [he,hl,h.site.phase.1]

theorem Tube.holo (h : Tube d s z) (A : Wall.Poly) : AnalyticAt ℂ (Atlas.graph A) z := by
  have hp := h.site.phase.1
  rcases h.dist with ⟨ha,_⟩|⟨ha,_⟩
  · exact Radius.holo ⟨by positivity,le_rfl,Or.inl ha⟩ h.site.phase h.near A
  exact Radius.holo (ρ:=s/100) ⟨by positivity,by linarith,Or.inr le_rfl⟩ h.site.phase
    (by linarith only [ha]) A

theorem Tube.depth (h : Tube d s z) : |z.im| ≤ 1 := by
  have hl := (Complex.abs_im_le_norm _).trans h.near
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hl
  linarith only [hl,h.site.phase.2,Real.pi_lt_four]

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
include ht hg

theorem Radius.slope (h : Radius s ρ) (hs : s ∈ Ioc 0 Real.pi) (hz : ‖z-s‖ ≤ ρ)
    (he : 2*ρ+s/24 < b*ρ) : ‖Atlas.graph A z-F s‖ ≤ b*‖z-s‖ := by
  rcases hz.eq_or_lt with hv|hv
  · exact (h.gap hs hz ht hg).trans (by rw [hv];exact he.le)
  have hd : DifferentiableOn ℂ (Atlas.graph A) (ball (s:ℂ) ρ) := by
    intro W hW
    rw [mem_ball,dist_eq_norm] at hW
    exact (h.holo hs hW.le A).differentiableAt.differentiableWithinAt
  have hb : MapsTo (Atlas.graph A) (ball (s:ℂ) ρ) (ball (Atlas.graph A s) (b*ρ)) := by
    intro W hw
    rw [mem_ball,dist_eq_norm] at hw
    rw [mem_ball,dist_eq_norm,Atlas.graph_real hg hs]
    exact (h.gap hs hw.le ht hg).trans_lt he
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hb
    (show z ∈ ball (s:ℂ) ρ by rwa [mem_ball,dist_eq_norm])
  rwa [dist_eq_norm,dist_eq_norm,Atlas.graph_real hg hs,mul_div_cancel_right₀ _ h.pos.ne'] at hu

theorem Tube.shift (h : Tube d s z) :
    ‖z-s‖ + ‖Atlas.graph A z-F s‖ ≤ room d s/2 := by
  have hp := h.site.phase.1
  rcases h.dist with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hr : Radius s (s/8) := ⟨by positivity,le_rfl,Or.inl ha⟩
    have hu := hr.slope ht hg h.site.phase h.near (b:=3) (by linarith only [hp])
    linarith only [hu,hb]
  have hr : Radius s (s/100) := ⟨by positivity,by linarith only [hp],Or.inr le_rfl⟩
  have hu := hr.slope ht hg h.site.phase (by linarith only [ha] : ‖z-s‖ ≤ s/100)
    (b:=7) (by linarith only [hp])
  linarith only [hu,hb]

theorem Tube.top (h : Tube d s z) : ‖Atlas.graph A z‖ ≤ 4 := by
  have hp := h.site.phase.1
  have he := norm_sub_le_norm_sub_add_norm_sub (Atlas.graph A z) (F s:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hg.cap _ h.site.phase).1] at he
  have hu := Atlas.graph_pi ht hg h.site.phase
  rcases h.dist with ⟨ha,_⟩|⟨ha,_⟩
  · linarith only [h.shift ht hg,he,hu,ha,Real.pi_lt_d2,norm_nonneg (z-s),
      show room d s ≤ s from min_le_left _ _]
  have hr : Radius s (s/100) := ⟨by positivity,by linarith only [hp],Or.inr le_rfl⟩
  have hx := hr.gap h.site.phase (by linarith only [ha] : ‖z-s‖ ≤ s/100) ht hg
  linarith only [he,hu,hx,h.site.phase.2,Real.pi_lt_d2]

end
end VortexM2.Reach
