import VortexM2.LocalizedPhaseBump
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace VortexM2
open Filter Set
open scoped Topology

theorem weighted_norm_tendsto_zero_of_rows (T : WeightedBanach →L[ℝ] WeightedBanach)
    (L : PhaseInterval → WeightedBanach →L[ℝ] ℝ) (hL : Continuous L)
    (heval : ∀ d x, (T x).1 d = L d x)
    (b : ℕ → WeightedBanach) (hb : ∀ n, ‖b n‖ = 1)
    (hpt : ∀ d, Tendsto (fun n => L d (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => T (b n)) atTop (𝓝 0) := by
  have hLoc : TendstoLocallyUniformly (fun n d => L d (b n)) (fun _ => (0:ℝ)) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro e he d
    have hhalf : 0 < e/2 := half_pos he
    have hU : {z | ‖L z-L d‖ < e/2} ∈ 𝓝 d := by
      have ha := (hL.continuousAt (x:=d)).eventually_mem (Metric.ball_mem_nhds (L d) hhalf)
      simpa only [Metric.mem_ball,dist_eq_norm] using ha
    refine ⟨_,hU,?_⟩
    filter_upwards [(hpt d).eventually_mem (Metric.ball_mem_nhds 0 hhalf)] with n hn z hz
    rw [Metric.mem_ball,dist_zero_right] at hn
    have hZ : ‖L z (b n) - L d (b n)‖ < e/2 := by
      have hOp := (L z-L d).le_opNorm (b n)
      rw [hb n,mul_one] at hOp
      exact hOp.trans_lt hz
    have hR := (norm_add_le (L z (b n) - L d (b n)) (L d (b n)))
    rw [sub_add_cancel] at hR
    rw [dist_comm,dist_zero_right]
    linarith
  have hU := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hLoc
  rw [Metric.tendsto_atTop]
  intro e he
  rcases Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hU) (e/2) (half_pos he))
    with ⟨N,hN⟩
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_zero_right]
  have hB : ‖(T (b n)).1‖ ≤ e/2 := by
    apply (ContinuousMap.norm_le _ (half_pos he).le).2
    intro d
    have hh := hN n hn d
    rw [dist_comm,dist_zero_right] at hh
    rw [heval]
    exact hh.le
  change ‖(T (b n)).1‖ < e
  linarith

#print axioms weighted_norm_tendsto_zero_of_rows
end VortexM2
