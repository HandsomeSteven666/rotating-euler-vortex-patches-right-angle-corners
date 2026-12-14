import VortexM2.MonotoneBand
import VortexM2.MfoldDirectional

/-! The product topology need not be metrizable. Pulling back convergence on
the rational angles gives a countably generated filter that is sufficient for
dominated convergence at every continuity point of the limiting profile. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Band
open Sector
noncomputable section

structure Cone (L U : ℝ → ℝ) (M κ : ℝ) : Prop extends Walls L U M where
  kpos : 0 ≤ κ
  upper : ∀ d ∈ Ioc 0 Real.pi, U d ≤ κ*d
  zero : U 0 = 0
  lower : ∀ d ∈ Ioc 0 Real.pi, 0 < L d

variable {L U G : ℝ → ℝ} {M κ : ℝ}

theorem Cone.cap (w : Cone L U M κ) (hg : G ∈ strip L U) : Cap G M κ :=
  fun d hd => ⟨(w.low d).trans (hg.1.1 d),(hg.1.2 d).trans (w.high d),
    (hg.1.2 d).trans (w.upper d hd)⟩

def sample (G : ℝ → ℝ) (r : ℚ) := G r
def test (L U G : ℝ → ℝ) :=
  comap sample (𝓝 (sample G)) ⊓ 𝓟 (strip L U)

theorem sample_le (L U G : ℝ → ℝ) : 𝓝[strip L U] G ≤ test L U G := by
  have hc : Continuous sample := continuous_pi fun r => continuous_apply (r:ℝ)
  exact inf_le_inf (map_le_iff_le_comap.mp hc.continuousAt) le_rfl

theorem sample_mem (L U G : ℝ → ℝ) : ∀ᶠ g in test L U G, g ∈ strip L U :=
  (show ∀ᶠ g in 𝓟 (strip L U), g ∈ strip L U from eventually_principal.mpr (fun _ h => h)).filter_mono
    inf_le_right

theorem sample_limit (L U : ℝ → ℝ) {d : ℝ} (h : ContinuousAt G d) :
    Tendsto (fun g => g d) (test L U G) (𝓝 (G d)) := by
  have hq (r : ℚ) : Tendsto (fun g => g (r:ℝ)) (test L U G) (𝓝 (G r)) :=
    (tendsto_pi_nhds.mp (show Tendsto sample (test L U G) (𝓝 (sample G)) from
      tendsto_comap.mono_left inf_le_left)) r
  rw [tendsto_order]
  constructor
  · intro a ha
    have hv : ∀ᶠ x in 𝓝 d, a < G x := h.eventually (eventually_gt_nhds ha)
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hv
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn (sub_lt_self d hε)
    have hr : a < G r := he (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [sample_mem L U G,(hq r).eventually_const_lt hr] with g hg hu
    exact hu.trans_le (hg.2 h2.le)
  · intro a ha
    have hv : ∀ᶠ x in 𝓝 d, G x < a := h.eventually (eventually_lt_nhds ha)
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hv
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn (lt_add_of_pos_right d hε)
    have hr : G r < a := he (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [sample_mem L U G,(hq r).eventually_lt_const hr] with g hg hu
    exact (hg.2 h1.le).trans_lt hu

theorem inner_cont (m : ℕ) {d t s : ℝ} (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) :
    Continuous (fun b => inner m d s b t) := by
  obtain ⟨a,b,c⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt a y)
      (kernelN_ne_of_cos_lt b (t-y)) (kernelN_ne_of_cos_lt c (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
  exact intervalIntegral.continuous_primitive (((weight_cont m).mul hK).intervalIntegrable) _

theorem continuous_H {m : ℕ} (hm : 1 ≤ m) (w : Cone L U M κ) {d t : ℝ}
    (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t) :
    ContinuousOn (fun g => H m g d t) (strip L U) := by
  intro G hG
  letI : (test L U G).IsCountablyGenerated := by unfold test; infer_instance
  let F (g : ℝ → ℝ) (s : ℝ) := inner m d s (g s) t
  let B (s : ℝ) := κ * rowBound m d |t| M s
  have hmem := sample_mem L U G
  have hi (g : ℝ → ℝ) (hg : g ∈ strip L U) : Integrable (F g) Sector.μ :=
    inner_int hm hd ht (Monotone.measurable hg.2) (w.cap hg)
  have hme : ∀ᶠ g in test L U G, AEStronglyMeasurable (F g) Sector.μ :=
    hmem.mono fun g hg => (hi g hg).aestronglyMeasurable
  have hb : ∀ᶠ g in test L U G, ∀ᵐ s ∂Sector.μ, ‖F g s‖ ≤ B s := by
    filter_upwards [hmem] with g hg
    filter_upwards [regular_ae d] with s hs
    obtain ⟨ha,hb,hc⟩ := w.cap hg s hs.1
    exact inner_bound hm hd hs ht le_rfl ha hb hc
  have hgc : ∀ᵐ s ∂Sector.μ, ContinuousAt G s := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    exact (Monotone.countable_not_continuousAt hG.2).measure_zero _
  have hl : ∀ᵐ s ∂Sector.μ, Tendsto (fun g => F g s) (test L U G) (𝓝 (F G s)) := by
    filter_upwards [regular_ae d,hgc] with s hs hc
    exact (inner_cont m hd hs (t := t)).continuousAt.tendsto.comp (sample_limit L U hc)
  have hh := tendsto_integral_filter_of_dominated_convergence B hme hb
    ((row_integrable m d |t| M).const_mul κ) hl
  change Tendsto _ _ (𝓝 (H m G d t))
  rw [H_eq hm hd ht (Monotone.measurable hG.2) (w.cap hG)]
  refine ((hh.const_mul (1/(4*Real.pi))).mono_left (sample_le L U G)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (H_eq hm hd ht (Monotone.measurable hg.2) (w.cap hg)).symm

#print axioms continuous_H
end
end VortexM2.Band
