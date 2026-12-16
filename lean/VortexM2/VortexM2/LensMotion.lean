import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {U₁ U₂ : ℂ}

theorem angle (hW : BoundaryLog.Lens d s Z) (hs : s ≤ 96*d) : ‖Z‖ ≤ 192*d := by
  have hp := hW.site.phase.1
  have he := norm_sub_le_norm_sub_add_norm_sub Z (s:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he
  linarith only [he,hW.region.close,hs,hp]

theorem graph (hW : BoundaryLog.Lens d s Z) (hs : s ≤ 96*d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) : ‖Atlas.graph A Z‖ ≤ 288*d := by
  have he := norm_sub_le_norm_sub_add_norm_sub (Atlas.graph A Z) (F s:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hg.cap _ hW.site.phase).1] at he
  linarith only [he,graph_lip ht hg hW.site.phase hW.inside,hW.close,
    show room d s ≤ s from min_le_left _ _,hs,hW.site.phase.1,
    Atlas.graph_bound ht hg hW.site.phase]

theorem exp_delta (hz : ‖Z‖ ≤ 512*d) (hd : d ≤ 1/2^24) :
    ‖Complex.exp Z-1‖ ≤ 1024*d := by
  have hx : ‖Z‖ ≤ 1 := by linarith only [hz,hd]
  have he := norm_sub_le_norm_sub_add_norm_sub (Complex.exp Z-1) Z 0
  rw [sub_zero,sub_zero] at he
  linarith only [he,Complex.norm_exp_sub_one_sub_id_le hx,
    mul_le_mul_of_nonneg_right hx (norm_nonneg Z),hz]

theorem base_motion (hm : 2 ≤ m) (hd : d ≤ 1/2^24) (hz : ‖Atlas.graph A Z‖ ≤ 288*d) :
    ‖baseRadius A m Z-1‖ ≤ 1024*d := by
  apply exp_delta _ hd
  rw [norm_neg,norm_div,Complex.norm_natCast]
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  refine (div_le_self (norm_nonneg _) hh).trans ?_
  linarith only [hz,norm_nonneg (Atlas.graph A Z)]

end
end VortexM2.Lens
