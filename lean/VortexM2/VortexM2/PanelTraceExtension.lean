import VortexM2.PanelTraceMajorant

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

def affine (a h : ℝ) (Z : ℂ) := (↑(a+h/2:ℝ):ℂ) + (↑(h/2:ℝ):ℂ)*Z

theorem affine_real (a h x : ℝ) : affine a h x = (locate a h x:ℂ) := by
  unfold affine locate
  push_cast
  ring

theorem ellipse (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hh : 0 ≤ h) (hl : 1 ≤ a) (hu : a+h ≤ 128)
    (hc : 5/4*(h/2) < spanL (a+h/2)) :
    TracePanel.Extension unitAnnulus (2^438) (normalized m F α ∘ locate a h) := by
  have hs : a+h/2 ∈ Icc (1:ℝ) 128 :=
    ⟨by linarith only [hl,hh],by linarith only [hu,hh]⟩
  let f := holomorphic A m F α
  have he : joukowskiPull (f ∘ affine a h) = f ∘ panelJoukowski (a+h/2) (h/2) := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by ring)
  have hb (W : ℂ) (hw : W ∈ unitAnnulus) :
      AnalyticAt ℂ f (panelJoukowski (a+h/2) (h/2) W) ∧
        ‖f (panelJoukowski (a+h/2) (h/2) W)‖ ≤ 2^438 := by
    obtain ⟨h1,h2⟩ := Disk.radii hw
    have hd := panelJoukowski_distance_exact_scale (m:=a+h/2) (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)) h1 h2
    rw [dist_eq_norm] at hd
    exact majorant ht hg hm hs (hd.trans_lt hc) ha
  refine ⟨f ∘ affine a h,?_,?_,?_⟩
  · rw [he]
    intro W hw
    have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (Disk.radii hw).1)
    exact (hb W hw).1.comp (panelJoukowski_analyticAt hn)
  · rw [he];exact fun W hw => (hb W hw).2
  intro x hx
  rw [Function.comp_apply,affine_real]
  exact holomorphic_real ht hg hm (hl.trans (locate_range hh hx).1) α

end
end VortexM2.PanelTrace
