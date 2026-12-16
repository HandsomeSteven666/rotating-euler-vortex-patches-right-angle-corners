import VortexM2.PanelTraceNormalize
import VortexM2.PanelSound
import VortexM2.HolEnergy

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {G : ℝ → ℝ} {B η : ℝ}

def spectrum (n : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range n, |RootGrid.coeff n f j|

theorem interp_le (n : ℕ) (F : ℝ → ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    |RootGrid.interp n F x| ≤ spectrum n F := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one i hx.1 hx.2)

theorem perturbed (hn : n ∈ Ioc 0 512) (hx : x ∈ Icc (-1:ℝ) 1)
    (h : ∀ i < n, |F (RootGrid.node n i) - G (RootGrid.node n i)| ≤ noise) :
    |RootGrid.interp n F x - RootGrid.interp n G x| ≤ 32*noise := by
  have hi : RootGrid.interp n F x - RootGrid.interp n G x =
      RootGrid.interp n (fun y => F y-G y) x := by
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  rw [hi]
  have hh : (n:ℝ) ≤ 512 := by exact_mod_cast hn.2
  apply le_of_sq_le_sq _ (by unfold noise;positivity)
  exact (Hol.interpolation_bound hn.1 hx (F:=fun y => F y-G y) h).trans
    (by unfold noise;linarith only [hh])

theorem extend (he : TracePanel.Extension unitAnnulus B F) (hn : n ∈ Ioc 0 512)
    (h : ∀ i < n, |F (RootGrid.node n i) - G (RootGrid.node n i)| ≤ noise)
    (hs : spectrum n G + 32*noise + 8*B/2^n ≤ η) (hx : x ∈ Icc (-1:ℝ) 1) :
    |F x| ≤ η := by
  obtain ⟨f,ha,hb,hf⟩ := he
  have hm := RootGrid.analytic_error ha hb hn.1 hx
  rw [hf x hx,TracePanel.interp_match hf] at hm
  have ht := perturbed hn hx h
  have hv := (abs_sub_abs_le_abs_sub _ _).trans ht
  have hu := (abs_sub_abs_le_abs_sub _ _).trans hm
  linarith only [hv,hu,hs,interp_le n G hx]

end
end VortexM2.PanelTrace
