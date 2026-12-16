import VortexM2.PanelTraceTier
import VortexM2.PanelTracePhaseStep

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ}

variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hg

theorem wide_majorant (hm : m ∈ Icc 2 3) (hl : L ∈ Icc (1:ℝ) (9+20*(k:ℝ)))
    (hz : ‖Z-L‖ < strideL L) (ha : |areaMean m F-target m α| ≤ slack) :
    AnalyticAt ℂ (holomorphic A m F α) Z ∧ ‖holomorphic A m F α Z‖ ≤ cap k := by
  have hh : 1 ≤ ‖((4*Real.pi:ℝ):ℂ)*Z‖ := by
    have he := (abs_le.mp (abs_norm_sub_norm_le Z (L:ℂ))).1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hl.1)] at he
    have h1 : 1/2 ≤ ‖Z‖ := by linarith only [he,hz,stride_le L,hl.1]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 4*Real.pi)]
    exact le_trans (by linarith only [Real.pi_gt_three] : 1 ≤ 4*Real.pi*(1/2))
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hh)
  have hd := Limit.angle_phase hl.1
  have hc := phase_step hl.1 hz
  have hp : AnalyticAt ℂ phase Z :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id).cexp
  obtain ⟨hu,hv⟩ := broad_lift ht hb hg hm hd hc ha
  refine ⟨(hu.comp hp).div (analyticAt_const.mul analyticAt_id) hn,?_⟩
  rw [holomorphic,norm_div]
  exact (div_le_self (norm_nonneg _) hh).trans (tier_bound hd (angle_tier hl.2) hc.le hv)

theorem wide_ellipse
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hh : 0 ≤ h) (hl : 1 ≤ a) (hu : a+h ≤ 9+20*(k:ℝ))
    (hc : 5/4*(h/2) < strideL (a+h/2)) :
    TracePanel.Extension unitAnnulus (cap k) (normalized m F α ∘ locate a h) := by
  have hs : a+h/2 ∈ Icc (1:ℝ) (9+20*(k:ℝ)) :=
    ⟨by linarith only [hl,hh],by linarith only [hu,hh]⟩
  let f := holomorphic A m F α
  have he : joukowskiPull (f ∘ affine a h) = f ∘ panelJoukowski (a+h/2) (h/2) := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by ring)
  have hb' (W : ℂ) (hw : W ∈ unitAnnulus) :
      AnalyticAt ℂ f (panelJoukowski (a+h/2) (h/2) W) ∧
        ‖f (panelJoukowski (a+h/2) (h/2) W)‖ ≤ cap k := by
    obtain ⟨h1,h2⟩ := Disk.radii hw
    have hd := panelJoukowski_distance_exact_scale (m:=a+h/2) (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)) h1 h2
    rw [dist_eq_norm] at hd
    exact wide_majorant ht hb hg hm hs (hd.trans_lt hc) ha
  refine ⟨f ∘ affine a h,?_,?_,?_⟩
  · rw [he]
    intro W hw
    have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (Disk.radii hw).1)
    exact (hb' W hw).1.comp (panelJoukowski_analyticAt hn)
  · rw [he];exact fun W hw => (hb' W hw).2
  intro x hx
  rw [Function.comp_apply,affine_real]
  exact holomorphic_real ht hg hm (hl.trans (locate_range hh hx).1) α

end
end VortexM2.PanelTrace
