import VortexM2.BoughField
import VortexM2.CrownEllipse

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace RootGrid
open Canopy (Site)

structure Window (a h : ℝ) : Prop where
  width : 0 ≤ h
  lo : 20 ≤ a
  hi : a+h ≤ 128
  left : 14 ≤ a-3*h/10

theorem wide {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ (joukowskiPull f) (ringDomain (14/5)))
    (hb : ∀ z ∈ ringDomain (14/5), ‖joukowskiPull f z‖ ≤ 2^22) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(f (x:ℂ)).re-interp 64 (fun t => (f (t:ℂ)).re) x| ≤ 1/10^21 := by
  have hs := ring_subset (show (2:ℝ) ≤ 14/5 by norm_num)
  have hc : AnalyticOnNhd ℂ (joukowskiPull f) unitAnnulus := fun z hz => ha z (hs hz)
  have hd : ∀ z ∈ unitAnnulus, ‖joukowskiPull f z‖ ≤ 2^22 := fun z hz => hb z (hs hz)
  refine (series_error (M:=2^22) (r:=1/(14/5)) (by decide : 0 < 64) hx
    (analytic_series hc hd) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  rintro (_|k) hk
  · omega
  rw [RootGrid.modes,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_ring (by norm_num) ha hb _) two_pos.le

theorem ellipse (ha : Window a h) (hw : Z ∈ ringDomain (14/5)) :
    14 ≤ (panelJoukowski (a+h/2) (h/2) Z).re := by
  have hr := ring_iff.mp hw
  have hp : 0 < ‖Z‖ := by linarith only [hr.1]
  have h1 : ‖Z‖ + ‖Z‖⁻¹ ≤ 16/5 := by
    rw [← le_sub_iff_add_le',← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2),hp]
  have h2 : ‖Z+Z⁻¹‖ ≤ 16/5 := (norm_add_le _ _).trans (by rw [norm_inv];exact h1)
  have hh := ha.width
  have h3 : ‖panelJoukowski (a+h/2) (h/2) Z-((a+h/2:ℝ):ℂ)‖ ≤ h/2*(16/5)/2 := by
    rw [panelJoukowski,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ h/2 by positivity),Complex.norm_ofNat]
    gcongr
  have hv := (abs_le.mp ((Complex.abs_re_le_norm _).trans h3)).1
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  linarith only [hv,ha.left]

def table (A : Wall.Poly) (m : ℕ) (a h x t : ℝ) := (total A m x (locate a h t)).re

def samples (A : Wall.Poly) (m : ℕ) (a h t : ℝ) :=
  Canopy.stencil (fun x => table A m a h x t)

theorem node (ht : audit A = true) (hm : m ∈ Icc 2 3) (ha : Window a h)
    (hx : Site x) (ht' : t ∈ Icc (-1:ℝ) 1) :
    |table A m a h x t-interp 64 (table A m a h x) t| ≤ 1/10^21 := by
  let f := total A m x
  have he : joukowskiPull (f ∘ affine a h) = f ∘ panelJoukowski (a+h/2) (h/2) := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by ring)
  have hh : AnalyticOnNhd ℂ (joukowskiPull (f ∘ affine a h)) (ringDomain (14/5)) := by
    rw [he]
    intro W hw
    have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/(14/5)).trans_le (ring_iff.mp hw).1)
    exact (total_bound ht hm hx (ellipse ha hw)).1.comp (panelJoukowski_analyticAt hn)
  have hb : ∀ W ∈ ringDomain (14/5), ‖joukowskiPull (f ∘ affine a h) W‖ ≤ 2^22 := by
    rw [he]
    exact fun W hw => (total_bound ht hm hx (ellipse ha hw)).2
  have hv := wide hh hb ht'
  simp only [Function.comp_apply,affine_real] at hv
  exact hv

theorem stencil_bound (ht : audit A = true) (hm : m ∈ Icc 2 3) (ha : Window a h)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |samples A m a h x-interp 64 (samples A m a h) x| ≤ 96/10^21 := by
  have he := Canopy.stencil_change (F:=fun s => table A m a h s x)
    (G:=fun s => interp 64 (table A m a h s) x)
    (by norm_num : (0:ℝ) ≤ 1/10^21) (fun s hs => node ht hm ha hs hx)
  rw [Canopy.exchange (table A m a h)] at he
  exact he.trans (by norm_num)

end
end VortexM2.Bough
