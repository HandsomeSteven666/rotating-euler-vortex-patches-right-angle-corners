import VortexM2.BoundaryLogWideRule

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open Moments (mid line arg)

def Disc (F : ℝ → ℝ) (a h R b : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, (∀ Z : ℂ, ‖Z-mid a h‖ ≤ h*((R+1)/4) → AnalyticAt ℂ f Z ∧ ‖f Z‖ ≤ b) ∧
    ∀ s ∈ Icc a (a+h), (f s).re = F s

theorem line_close {T : ℂ} (hh : 0 ≤ h) (ht : region R T) :
    ‖line a h T-mid a h‖ ≤ h*((R+1)/4) := by
  rw [show line a h T-mid a h = (h:ℂ)*(T-3/2) by unfold line mid;push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left ht hh

theorem Disc.cost (hr : 2 ≤ R) (hh : 0 < h) (he : Disc F a h R b) :
    |(∫ s in a..a+h, F s) - Moments.value F a h| ≤ h*(8/R^64*b) := by
  obtain ⟨f,hf,hg⟩ := he
  have hi (T : ℂ) (ht : region R T) : AnalyticAt ℂ (fun U => f (line a h U)) T :=
    (hf _ (line_close hh.le ht)).1.comp (f:=line a h)
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  have hb (T : ℂ) (ht : region R T) : ‖f (line a h T)‖ ≤ b := (hf _ (line_close hh.le ht)).2
  have hx := extended_gauss hr hi hb
  have hs (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) : (f (line a h t)).re = F (arg a h t) := by
    rw [Moments.line_real]
    apply hg
    unfold arg
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 hh.le,
      mul_le_mul_of_nonneg_left ht.2 hh.le]
  have hu : (∫ t in (1:ℝ)..2, (f (line a h t)).re) = ∫ t in (1:ℝ)..2, F (arg a h t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact hs
  rw [hu,FarQuad.rule_congr (F:=fun t => (f (line a h t)).re)
    (G:=fun t => F (arg a h t)) hs] at hx
  have hv := intervalIntegral.smul_integral_comp_mul_add (a:=(1:ℝ)) (b:=2) F h (a-h)
  rw [smul_eq_mul,show h*1+(a-h) = a by ring,show h*2+(a-h) = a+h by ring] at hv
  rw [← hv,Moments.value,← mul_sub,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hx hh.le

end
end VortexM2.BoundaryLog
