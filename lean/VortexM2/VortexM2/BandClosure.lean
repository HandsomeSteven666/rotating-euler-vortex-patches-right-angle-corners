import VortexM2.ConeSigns
import VortexM2.BandStrict

open Set Filter Topology
namespace VortexM2.Band
open Sector
noncomputable section

structure Inputs (m : ℕ) (L U : ℝ → ℝ) (M κ : ℝ) : Prop where
  cone : Cone L U M κ
  contact : Contact m L U
  linear : ∃ c > 0, ∀ d ∈ Ioc 0 Real.pi, c*d ≤ L d
  regular : ∀ G ∈ strip L U, Solves m G → StrictMonoOn G (Icc 0 Real.pi) →
    1/4 < speed m G → Trans m G

variable {L U G : ℝ → ℝ} {M κ : ℝ} {m : ℕ}

theorem slope_limit (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (h : Trans m G) (hc : CornerSigns m G) :
    Tendsto (fun d : ℝ => G d/d) (𝓝[>] 0) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min (ε/2) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hπ := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).1
  have hsmall : ∀ᶠ d in 𝓝[>] (0:ℝ), d < min Real.pi (G Real.pi/2) :=
    (eventually_lt_nhds (lt_min Real.pi_pos (half_pos hπ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc r ⟨hr,hr1⟩,self_mem_nhdsWithin,hsmall] with d ht hd hu
  have hd0 : 0 < d := hd
  have hd' : d ∈ Ioc 0 Real.pi := ⟨hd0,(lt_min_iff.mp hu).1.le⟩
  have hM : (1+r)*d ≤ G Real.pi := by nlinarith [(lt_min_iff.mp hu).2]
  have hp : 0 < (1-r)*d := mul_pos (sub_pos.mpr hr1) hd0
  have h0 : G 0 = 0 := le_antisymm ((hg.1.2 0).trans_eq w.zero) ((w.low 0).trans (hg.1.1 0))
  have hit (t : ℝ) (hpos : 0 < t) (hu : t ≤ G Real.pi) :
      ∃ x ∈ Ioc 0 Real.pi, G x = t := by
    obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc Real.pi_pos.le (continuous_solution hm w hg hs h)
      (show t ∈ Icc (G 0) (G Real.pi) from ⟨h0.trans_le hpos.le,hu⟩)
    exact ⟨x,⟨lt_of_le_of_ne hx.1 (by intro he; rw [← he,h0] at hxt; exact hpos.ne hxt),hx.2⟩,hxt⟩
  have hl : (1-r)*d ≤ G d := by
    obtain ⟨x,hx,he⟩ := hit _ hp (le_trans (by nlinarith) hM)
    have hx0 := hs x hx
    rw [he] at hx0
    have hxd : x < d := lt_of_not_ge fun hdx => ht.1.not_le
      (((angle m w hg hp.le).2 ⟨hd0.le,hd'.2⟩ ⟨hx.1.le,hx.2⟩ hdx).trans_eq hx0)
    exact he.symm.trans_le (hg.2 hxd.le)
  have hh' : G d ≤ (1+r)*d := by
    obtain ⟨x,hx,he⟩ := hit _ (by positivity) hM
    have hx0 := hs x hx
    rw [he] at hx0
    have hdx : d < x := lt_of_not_ge fun hxd => ht.2.not_le
      (hx0.symm.trans_le ((angle m w hg (by positivity : 0 ≤ (1+r)*d)).2
        ⟨hx.1.le,hx.2⟩ ⟨hd0.le,hd'.2⟩ hxd))
    exact (hg.2 hdx.le).trans_eq he
  have h1 := (le_div_iff₀ hd0).mpr hl
  have h2 := (div_le_iff₀ hd0).mpr hh'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def extendPhase (G : ℝ → ℝ) (d : ℝ) := G (clampPhase d)

theorem extend_eq (G : ℝ → ℝ) {d : ℝ} (hd : d ∈ Icc 0 Real.pi) : extendPhase G d = G d :=
  congrArg (fun x : PhaseInterval => G x) (clampPhase_at_interval ⟨d,hd⟩)

theorem flux_eq (m : ℕ) (G : ℝ → ℝ) : flux m (extendPhase G) = flux m G := by
  unfold flux
  congr 1
  apply intervalIntegral.integral_congr
  intro d hd
  rw [uIcc_of_le Real.pi_pos.le] at hd
  simp only [extend_eq G hd]

theorem H_ext (m : ℕ) (G : ℝ → ℝ) (d : ℝ) : H m (extendPhase G) d = H m G d := by
  funext t
  rw [H,H,flux_eq]
  unfold potential
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le Real.pi_pos.le] at hs
  simp only [extend_eq G hs]

theorem profile (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (h : Trans m G) (hc : CornerSigns m G) :
    Profile (extendPhase G) := by
  have h0 : extendPhase G 0 = 0 := (extend_eq G ⟨le_rfl,Real.pi_pos.le⟩).trans
    (le_antisymm ((hg.1.2 0).trans_eq w.zero) ((w.low 0).trans (hg.1.1 0)))
  refine ⟨(continuous_solution hm w hg hs h).restrict.comp clampPhase_continuous,h0,?_,?_⟩
  · intro d hd hπ
    rw [extend_eq G ⟨hd.le,hπ⟩]
    exact (interior_height w hg ⟨hd,hπ⟩).1
  · have he : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext d
      simp only [mem_diff,mem_Ici,mem_singleton_iff,mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
    rw [hasDerivWithinAt_iff_tendsto_slope,he]
    apply (slope_limit hm w hg hs h hc).congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds] with d hd hπ
    rw [slope_def_field,extend_eq G ⟨(show 0 < d from hd).le,hπ.le⟩,h0,sub_zero,sub_zero]

theorem realize (hm : 2 ≤ m) (e : Inputs m L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (hq : 1/4 < speed m G) :
    CertifiedMfoldRightAnglePatch m (extendPhase G) (speed m (extendPhase G)) := by
  have hm1 : 1 ≤ m := by omega
  have h := e.regular G hg hs (strict_solution e.cone hg hs) hq
  obtain ⟨c,hc,hl⟩ := e.linear
  have hu : Cap G M (max 1 κ) := by
    intro s hx
    obtain ⟨ha,hb,hu⟩ := e.cone.cap hg s hx
    exact ⟨ha,hb,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1.le)⟩
  have hc' := Corner.signs hm (le_max_left 1 κ) hc (Monotone.measurable hg.2) hu
    (fun s hx => (hl s hx).trans (hg.1.1 s))
  have g := profile hm1 e.cone hg hs h hc'
  refine Sector.strict hm g ?_ ?_
  · intro d hd
    rw [H_ext,extend_eq G ⟨hd.1.le,hd.2⟩,hs d hd]
  · intro d hd
    have hgt := interior_height e.cone hg hd
    have hd' := height_deriv (m := m) hm1 ⟨hd.1.le,hd.2⟩ hgt.1
      (Monotone.measurable hg.2) (e.cone.cap hg)
    rw [H_ext,extend_eq G ⟨hd.1.le,hd.2⟩,hd'.deriv,hs d hd,mul_zero,sub_zero,neg_ne_zero]
    exact (h d hd _ ⟨hgt.1,hg.2 hd.2⟩ (at_cut hg.2 d) (hs d hd)).ne'

#print axioms realize
end
end VortexM2.Band
