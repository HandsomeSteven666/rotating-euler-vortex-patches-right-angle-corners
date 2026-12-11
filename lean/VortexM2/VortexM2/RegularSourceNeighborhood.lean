import VortexM2.AnalyticRegularSource
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric
namespace VortexM2

theorem firstTrace_regular_real_identity {L t Gpd s : ℝ} (hL : L∈Icc (1:ℝ) (6/5))
    (hs : s∈Icc (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    let G := initialNewtonProfile
    complexRegTrace d t Gpd (s:ℂ) =
      ((Real.exp (-G s)*(deriv G s-Gpd)*
        (t+Real.log (kernelN s (G s))-Real.log (kernelDminus d t s (G s))):ℝ):ℂ) := by
  intro d G
  have hs' : s∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hs.1],by linarith [hs.2,Real.pi_gt_d2]⟩
  have hb := firstTrace_regular_panel_log_lower (g:=G s) (t:=t) hL hs
  have h₁ : 0≤kernelN s (G s) := (by norm_num : (0:ℝ)≤1/5).trans hb.1
  have h₂ : 0≤kernelDminus d t s (G s) := (by norm_num : (0:ℝ)≤1/20).trans hb.2
  unfold complexRegTrace
  rw [complexNewCenter_real hs',complexNewCenter_deriv_real hs',
    complexRegN_real hs',complexRegD_real hs',
    ← Complex.ofReal_log h₁,← Complex.ofReal_log h₂]
  push_cast
  rfl

theorem firstTrace_uniform_analytic_neighborhood {L t Gpd : ℝ} (hL : L∈Icc (1:ℝ) (6/5)) :
    let K := Complex.ofReal '' Icc (1:ℝ) 2
    let d := Real.pi*Real.exp (1-L)
    ∃ δ>0, ∃ M, AnalyticOnNhd ℂ (complexRegTrace d t Gpd) (cthickening δ K) ∧
      ∀ z∈cthickening δ K, ‖complexRegTrace d t Gpd z‖ ≤ M := by
  intro K d
  let U := {z | AnalyticAt ℂ (complexRegTrace d t Gpd) z}
  have hU : IsOpen U := isOpen_analyticAt _ _
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : K⊆U := by
    rintro z ⟨s,hs,rfl⟩
    exact firstTrace_analyticAt (t:=t) (Gpd:=Gpd) hL hs
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hsub
  have ha : AnalyticOnNhd ℂ (complexRegTrace d t Gpd) (cthickening δ K) := fun z hz => hδU hz
  obtain ⟨M,hM⟩ := (hK.cthickening (r:=δ)).bddAbove_image ha.continuousOn.norm
  exact ⟨δ,hδ,M,ha,fun z hz => hM ⟨z,hz,rfl⟩⟩

#print axioms firstTrace_regular_real_identity
#print axioms firstTrace_uniform_analytic_neighborhood
end VortexM2
