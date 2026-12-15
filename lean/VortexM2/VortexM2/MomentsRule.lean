import VortexM2.MomentsPanel

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def Cell (F : ℝ → ℝ) (a h B : ℝ) : Prop :=
  |(∫ t in (1:ℝ)..2, F (arg a h t)) - rule (fun t => F (arg a h t))| ≤ error B

theorem cell {f : ℂ → ℂ} (p : Panel a h)
    (he : ∀ Z, Atlas.Region (mid a h) Z → AnalyticAt ℂ f Z ∧ ‖f Z‖ ≤ b)
    (hr : ∀ s ∈ Ioc 0 Real.pi, f s = (F s:ℂ)) : Cell F a h b := by
  have hi (T : ℂ) (ht : circle T) : AnalyticAt ℂ (fun U => f (line a h U)) T :=
    (he _ (p.region ht)).1.comp (f:=line a h)
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  have hb (T : ℂ) (ht : circle T) : ‖f (line a h T)‖ ≤ b := (he _ (p.region ht)).2
  have hg := FarQuad.gauss hi hb
  have hs (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) : (f (line a h t)).re = F (arg a h t) := by
    rw [line_real,hr _ (p.real ht),Complex.ofReal_re]
  have hx : (∫ t in (1:ℝ)..2, (f (line a h t)).re) = ∫ t in (1:ℝ)..2, F (arg a h t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact hs
  unfold Cell
  rwa [hx,FarQuad.rule_congr (F:=fun t => (f (line a h t)).re)
    (G:=fun t => F (arg a h t)) hs] at hg

def value (F : ℝ → ℝ) (a h : ℝ) := h*rule (fun t => F (arg a h t))

theorem price (p : Panel a h) (he : Cell F a h b) :
    |(∫ s in a..a+h, F s) - value F a h| ≤ h*error b := by
  have hh := intervalIntegral.smul_integral_comp_mul_add (a:=(1:ℝ)) (b:=2) F h (a-h)
  rw [smul_eq_mul,show h*1+(a-h) = a by ring,show h*2+(a-h) = a+h by ring] at hh
  rw [← hh,value,← mul_sub,abs_mul,abs_of_pos p.step]
  exact mul_le_mul_of_nonneg_left he p.step.le

end
end VortexM2.Moments
