import VortexM2.BandSolution

/-! A negative derivative at each zero in a possible vertical jump excludes a second crossing.
This implies continuity of a monotone fixed profile, including at π. -/
open Set Filter Topology
namespace VortexM2.Band
open Sector
noncomputable section

private theorem no_rise {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hz : ∀ t ∈ Icc a b, f t = 0 → ∃ v < 0, HasDerivAt f v t)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) : False := by
  have hleft : ∃ u ∈ Ico a b, f u < 0 := by
    rcases ha.eq_or_lt with he|h
    · obtain ⟨v,hv,hd⟩ := hz a ⟨le_rfl,hab.le⟩ he
      have hh := (hasDerivAt_iff_tendsto_slope.mp hd).eventually_lt_const hv
      have hu : ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a b := Ioo_mem_nhdsGT hab
      obtain ⟨u,hu,hs⟩ := (hu.and (hh.filter_mono (nhdsGT_le_nhdsNE _))).exists
      rw [slope_def_field,he,sub_zero,div_neg_iff] at hs
      exact ⟨u,⟨hu.1.le,hu.2⟩,hs.resolve_left (fun h => not_lt.mpr (sub_pos.mpr hu.1).le h.2) |>.1⟩
    exact ⟨a,⟨le_rfl,hab⟩,h⟩
  obtain ⟨u,hu,hf⟩ := hleft
  have hc' := hc.mono (Icc_subset_Icc_left hu.1)
  let S := {x | x ∈ Icc u b ∧ f x = 0}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc' (continuousOn_const (c := (0:ℝ)))) (fun _ h => h.1)
  have hn : S.Nonempty := intermediate_value_Icc hu.2.le hc' ⟨hf.le,hb⟩
  obtain ⟨r,hr⟩ := hS.exists_isLeast hn
  have hr0 := hr.1.2
  have hur : u < r := lt_of_le_of_ne hr.1.1.1 (fun h => hf.ne (by rw [h,hr0]))
  obtain ⟨v,hv,hd⟩ := hz r ⟨hu.1.trans hur.le,hr.1.1.2⟩ hr0
  have hh := (hasDerivAt_iff_tendsto_slope.mp hd).eventually_lt_const hv
  have hq : ∀ᶠ q in 𝓝[<] r, q ∈ Ioo u r := Ioo_mem_nhdsLT hur
  obtain ⟨q,hq,hsl⟩ := (hq.and (hh.filter_mono (nhdsLT_le_nhdsNE _))).exists
  rw [slope_def_field,hr0,sub_zero,div_neg_iff] at hsl
  have hpos : 0 < f q := (hsl.resolve_right (fun h => not_lt.mpr (sub_nonpos.mpr hq.2.le) h.2)).1
  have hqb := hq.2.le.trans hr.1.1.2
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc hq.1.le
    (hc'.mono (Icc_subset_Icc_right hqb)) (show (0:ℝ) ∈ Icc (f u) (f q) from ⟨hf.le,hpos.le⟩)
  exact not_lt.mpr (hr.2 (show p ∈ S from ⟨⟨hp.1,hp.2.trans hqb⟩,he⟩)) (hp.2.trans_lt hq.2)

variable {m : ℕ} {L U G : ℝ → ℝ} {M κ d t : ℝ}

/-- The completed monotone graph, with vertical segments at jumps. -/
def Cut (G : ℝ → ℝ) (d t : ℝ) : Prop :=
  (∀ x ∈ Ioc 0 Real.pi, x < d → G x ≤ t) ∧ (∀ x ∈ Ioc 0 Real.pi, d < x → t ≤ G x)

theorem at_cut (hg : Monotone G) (d : ℝ) : Cut G d (G d) :=
  ⟨fun _ _ h => hg h.le,fun _ _ h => hg h.le⟩

def Trans (m : ℕ) (G : ℝ → ℝ) :=
  ∀ d ∈ Ioc (0:ℝ) Real.pi, ∀ t ∈ Ioc 0 (G Real.pi), Cut G d t →
    H m G d t = 0 → 0 < boundary m G d t

theorem no_cross (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (h : Trans m G) (hd : d ∈ Ioc 0 Real.pi)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ G Real.pi) (hab : a < b)
    (ca : Cut G d a) (cb : Cut G d b)
    (hn : H m G d a ≤ 0) (hp : 0 ≤ H m G d b) : False := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) := height_deriv hm ⟨hd.1.le,hd.2⟩
    (ha.trans_le ht.1) (Monotone.measurable hg.2) (w.cap hg)
  apply no_rise hab (fun t ht => (hh t ht).continuousAt.continuousWithinAt) _ hn hp
  intro t ht hz
  have ct : Cut G d t := ⟨fun x hx hs => (ca.1 x hx hs).trans ht.1,
    fun x hx hs => ht.2.trans (cb.2 x hx hs)⟩
  refine ⟨_,?_,hh t ht⟩
  rw [hz,mul_zero,sub_zero]
  exact neg_neg_of_pos (h d hd t ⟨ha.trans_le ht.1,ht.2.trans hb⟩ ct hz)

/-- A cluster value above an interior point or above π is itself a root,
by continuity in d and the uniform Lipschitz estimate in height. -/
theorem cluster_root (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 M)
    (he : MapClusterPt t (𝓝[Icc 0 Real.pi] d) G) : Cut G d t ∧ H m G d t = 0 := by
  let l := comap G (𝓝 t) ⊓ 𝓝[Icc 0 Real.pi] d
  haveI : NeBot l := by
    unfold MapClusterPt ClusterPt at he
    rwa [← Filter.push_pull',map_neBot_iff] at he
  have hL : l ≤ 𝓝[Icc 0 Real.pi] d := inf_le_right
  have hx : l ≤ 𝓝 d := hL.trans nhdsWithin_le_nhds
  have hy : Tendsto G l (𝓝 t) := tendsto_iff_comap.mpr inf_le_left
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x _ h
    exact ge_of_tendsto hy (((eventually_gt_nhds h).filter_mono hx).mono fun _ u => hg.2 u.le)
  · intro x _ h
    exact le_of_tendsto hy (((eventually_lt_nhds h).filter_mono hx).mono fun _ u => hg.2 u.le)
  have clim : Tendsto (fun x => scaled m G x t) l (𝓝 (scaled m G d t)) :=
    (((angle m w hg ht.1.le).1 d ⟨hd.1.le,hd.2⟩).tendsto.mono_left hL).const_mul _
  have zlim : Tendsto (fun x => scaled m G x t) l (𝓝 0) := by
    have hb : Tendsto (fun x => bound m M * |G x-t|) l (𝓝 0) := by
      simpa only [sub_self,abs_zero,mul_zero] using
        (hy.sub_const t).abs.const_mul (bound m M)
    apply squeeze_zero_norm' _ hb
    filter_upwards [(show Icc (0:ℝ) Real.pi ∈ l from hL self_mem_nhdsWithin),
      (eventually_gt_nhds hd.1).filter_mono hx] with x hx hx0
    have hi : x ∈ Ioc 0 Real.pi := ⟨hx0,hx.2⟩
    have hu := scaled_lip hm w hg hx ht (interior_height w hg hi)
    rw [show scaled m G x (G x) = 0 by rw [scaled,hs x hi,mul_zero],zero_sub,abs_neg] at hu
    exact hu
  exact (mul_eq_zero.mp (tendsto_nhds_unique clim zlim)).resolve_left (Real.exp_pos _).ne'

theorem continuous_solution (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (h : Trans m G) : ContinuousOn G (Icc 0 Real.pi) := by
  have hg0 : G 0 = 0 := le_antisymm ((hg.1.2 0).trans_eq w.zero) ((w.low 0).trans (hg.1.1 0))
  intro d hd
  rcases hd.1.eq_or_lt with rfl|hd'
  · change Tendsto G _ (𝓝 (G 0))
    rw [hg0]
    have hl : Tendsto (fun d => κ*d) (𝓝[Icc (0:ℝ) Real.pi] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul κ :
        Tendsto (fun d => κ*d) (𝓝[Icc (0:ℝ) Real.pi] 0) (𝓝 (κ*0)))
    apply squeeze_zero_norm' _ hl
    filter_upwards [self_mem_nhdsWithin] with s hx
    rw [Real.norm_eq_abs,abs_of_nonneg ((w.low s).trans (hg.1.1 s))]
    rcases hx.1.eq_or_lt with he|he
    · rw [← he,hg0,mul_zero]
    exact (w.cap hg s ⟨he,hx.2⟩).2.2
  have hd0 : d ∈ Ioc 0 Real.pi := ⟨hd',hd.2⟩
  have ha : d/2 ∈ Ioc 0 Real.pi := ⟨by linarith,by linarith [hd.2]⟩
  have hb : ∀ᶠ x in 𝓝[Icc (0:ℝ) Real.pi] d, G x ∈ Icc (G (d/2)) (G Real.pi) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (half_lt_self hd')).filter_mono
      nhdsWithin_le_nhds] with x hx hh
    exact ⟨hg.2 hh.le,hg.2 hx.2⟩
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb
  intro t ht he
  have ht0 := (interior_height w hg ha).1.trans_le ht.1
  have hM := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  obtain ⟨ct,hr⟩ := cluster_root hm w hg hs hd0 ⟨ht0,ht.2.trans hM⟩ he
  have hdG := at_cut hg.2 d
  rcases lt_trichotomy t (G d) with hlt|heq|hgt
  · exact (no_cross hm w hg h hd0 ht0 (hg.2 hd.2) hlt ct hdG hr.le (hs d hd0).ge).elim
  · exact heq
  · exact (no_cross hm w hg h hd0 (interior_height w hg hd0).1 ht.2 hgt hdG ct
      (hs d hd0).le hr.ge).elim

#print axioms continuous_solution
end
end VortexM2.Band
