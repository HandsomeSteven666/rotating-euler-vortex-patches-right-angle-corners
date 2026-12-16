import VortexM2.LensPhase
import VortexM2.LensLevel
import VortexM2.LensEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ} {B η δ ε : ℝ}

variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)
include ht hb hg

theorem majorant (hm : m ∈ Icc 2 3) (hl : 1 ≤ L) (he : L-1 ≤ k*(693/1000:ℝ))
    (hz : ‖Z-L‖ < Lens.radius L) (ha : |areaMean m F-target m α| ≤ slack) :
    AnalyticAt ℂ (holomorphic A m F α) Z ∧ ‖holomorphic A m F α Z‖ ≤ bound k := by
  have hh : 8 ≤ ‖((4*Real.pi:ℝ):ℂ)*Z‖ := by
    have he := (abs_le.mp (abs_norm_sub_norm_le Z (L:ℂ))).1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hl)] at he
    have h1 : 2/3 ≤ ‖Z‖ := by linarith only [he,hz,radius_le L,hl]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 4*Real.pi)]
    exact le_trans (by linarith only [Real.pi_gt_three] : 8 ≤ 4*Real.pi*(2/3))
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hh)
  have hd := Limit.angle_phase hl
  have hc := Lens.phase_step hl hz
  have hp : AnalyticAt ℂ PanelTrace.phase Z :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id).cexp
  obtain ⟨hu,hv⟩ := broad_lift ht hb hg hm hd hc ha
  refine ⟨(hu.comp hp).div (analyticAt_const.mul analyticAt_id) hn,?_⟩
  exact cost (norm_min hd (floor he) hc.le) hv hh

theorem extension
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hh : 0 ≤ h) (hl : 1 ≤ a) (hu : a+h-1 ≤ k*(693/1000:ℝ))
    (hc : 3/8*h < Lens.radius a) :
    TracePanel.Extension unitAnnulus (bound k) (normalized m F α ∘ locate a h) := by
  let f := holomorphic A m F α
  have he : joukowskiPull (f ∘ affine a h) = f ∘ panelJoukowski (a+h/2) (h/2) := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by ring)
  have hb' (W : ℂ) (hw : W ∈ unitAnnulus) :
      AnalyticAt ℂ f (panelJoukowski (a+h/2) (h/2) W) ∧
        ‖f (panelJoukowski (a+h/2) (h/2) W)‖ ≤ bound k := by
    obtain ⟨L,hL,hd⟩ := nearest a hh hw
    have hr : Lens.radius a ≤ Lens.radius L := by
      unfold Lens.radius
      split_ifs <;> norm_num
      linarith [hL.1]
    exact majorant ht hb hg hm (hl.trans hL.1)
      ((sub_le_sub_right hL.2 1).trans hu)
      (hd.trans_lt (hc.trans_le hr)) ha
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
end VortexM2.Lens
