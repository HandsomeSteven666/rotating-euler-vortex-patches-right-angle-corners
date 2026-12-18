import VortexM2.CrownField
import VortexM2.CanopyTable

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

open RootGrid PanelTrace
open Canopy (Site table total)

/-- Radius-three Laurent estimates, keeping the coarse real-variable bounds
on the original unit annulus for the series identity. -/
theorem wide {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ (joukowskiPull f) (ringDomain 3))
    (hb : ∀ z ∈ ringDomain 3, ‖joukowskiPull f z‖ ≤ 2^22) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(f (x:ℂ)).re-interp 64 (fun t => (f (t:ℂ)).re) x| ≤ 1/10^23 := by
  have hs := ring_subset (show (2:ℝ) ≤ 3 by norm_num)
  have hc : AnalyticOnNhd ℂ (joukowskiPull f) unitAnnulus := fun z hz => ha z (hs hz)
  have hd : ∀ z ∈ unitAnnulus, ‖joukowskiPull f z‖ ≤ 2^22 := fun z hz => hb z (hs hz)
  refine (series_error (M:=2^22) (r:=1/3) (by decide : 0 < 64) hx
    (analytic_series hc hd) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  rintro (_|k) hk
  · omega
  rw [RootGrid.modes,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_ring (by norm_num) ha hb _) two_pos.le

theorem ellipse (hw : Z ∈ ringDomain 3) :
    60 ≤ (panelJoukowski 103 25 Z).re := by
  have hr := ring_iff.mp hw
  have hp : 0 < ‖Z‖ := by linarith only [hr.1]
  have h1 : ‖Z‖ + ‖Z‖⁻¹ ≤ 10/3 := by
    rw [← le_sub_iff_add_le',← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)]
  have h2 : ‖Z+Z⁻¹‖ ≤ 10/3 := (norm_add_le _ _).trans (by rw [norm_inv]; exact h1)
  have h3 : ‖panelJoukowski 103 25 Z-(103:ℝ)‖ ≤ 25*(10/3)/2 := by
    rw [panelJoukowski,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 25),Complex.norm_ofNat]
    gcongr
  have hv := (abs_le.mp ((Complex.abs_re_le_norm _).trans h3)).1
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  linarith only [hv]


theorem node (ht : Disk.audit A = true) (hx : Site x) (ht' : t ∈ Icc (-1:ℝ) 1) :
    |table A x t-interp 64 (table A x) t| ≤ 1/10^23 := by
  let f := total A x
  have he : joukowskiPull (f ∘ affine 78 50) = f ∘ panelJoukowski 103 25 := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by push_cast;ring)
  have ha : AnalyticOnNhd ℂ (joukowskiPull (f ∘ affine 78 50)) (ringDomain 3) := by
    rw [he]
    intro W hw
    have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/3).trans_le (ring_iff.mp hw).1)
    exact (total_bound ht hx (ellipse hw)).1.comp (panelJoukowski_analyticAt hn)
  have hb : ∀ W ∈ ringDomain 3, ‖joukowskiPull (f ∘ affine 78 50) W‖ ≤ 2^22 := by
    rw [he]
    exact fun W hw => (total_bound ht hx (ellipse hw)).2
  have hv := wide ha hb ht'
  simp only [Function.comp_apply,affine_real] at hv
  exact hv

theorem stencil_bound (ht : Disk.audit A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |Canopy.samples F x-interp 64 (Canopy.samples F) x| ≤ 1/10^21 := by
  have he := Canopy.stencil_change (F:=fun s => table A s x)
    (G:=fun s => interp 64 (table A s) x)
    (by norm_num : (0:ℝ) ≤ 1/10^23) (fun s hs => node ht hs hx)
  rw [Canopy.samples_eq hg hx,Canopy.exchange (table A)] at he
  have hh : interp 64 (fun w => Canopy.stencil (fun s => table A s w)) x =
      interp 64 (Canopy.samples F) x := by
    rw [Hol.weights,Hol.weights]
    exact Finset.sum_congr rfl fun j _ => by rw [Canopy.samples_eq hg (RootGrid.node_mem 64 j)]
  rw [hh] at he
  exact he.trans (by norm_num)

end
end VortexM2.Crown
