import VortexM2.ProbeSpeed

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Topology

def Pinned (m : ℕ) (M : ℝ) (G : ℝ → ℝ) :=
  ∀ d ∈ Ioc 0 Real.pi, 0 ≤ H m G d (G d) ∧ (G d < M → H m G d (G d) = 0)

theorem cluster (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Pinned m M G) (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 M)
    (he : MapClusterPt t (𝓝[Icc 0 Real.pi] d) G) : Cut G d t ∧ 0 ≤ H m G d t ∧ (t < M → H m G d t = 0) := by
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
  have near : ∀ᶠ x in l, x ∈ Ioc 0 Real.pi := by
    filter_upwards [(show Icc (0:ℝ) Real.pi ∈ l from hL self_mem_nhdsWithin),
      (eventually_gt_nhds hd.1).filter_mono hx] with x hx hx0 using ⟨hx0,hx.2⟩
  have hb : Tendsto (fun x => bound m M * |G x-t|) l (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      (hy.sub_const t).abs.const_mul (bound m M)
  have diff : Tendsto (fun x => scaled m G x (G x)-scaled m G x t) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [near] with x hx
    rw [Real.norm_eq_abs]
    exact scaled_lip hm w hg ⟨hx.1.le,hx.2⟩ ht (interior_height w hg hx)
  have clim' : Tendsto (fun x => scaled m G x (G x)) l (𝓝 (scaled m G d t)) := by
    simpa only [sub_add_cancel,zero_add] using diff.add clim
  constructor
  · have h0 : 0 ≤ scaled m G d t := by
      apply ge_of_tendsto clim'
      filter_upwards [near] with x hx
      exact mul_nonneg (Real.exp_pos _).le (hs x hx).1
    exact nonneg_of_mul_nonneg_right h0 (Real.exp_pos _)
  intro hh
  have h0 : Tendsto (fun x => scaled m G x (G x)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near,hy.eventually (gt_mem_nhds hh)] with x hx hh'
    rw [scaled,(hs x hx).2 hh',mul_zero]
  exact (mul_eq_zero.mp (tendsto_nhds_unique clim' h0)).resolve_left (Real.exp_pos _).ne'

theorem continuous_pinned (hm : 1 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Pinned m M G) (h : Trans m G) : ContinuousOn G (Icc 0 Real.pi) := by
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
  obtain ⟨ct,hr,hz⟩ := cluster hm w hg hs hd0 ⟨ht0,ht.2.trans hM⟩ he
  have hdG := at_cut hg.2 d
  rcases lt_trichotomy t (G d) with hlt|heq|hgt
  · exact (no_cross hm w hg h hd0 ht0 (hg.2 hd.2) hlt ct hdG
      (hz (hlt.trans_le (interior_height w hg hd0).2)).le (hs d hd0).1).elim
  · exact heq
  · exact (no_cross hm w hg h hd0 (interior_height w hg hd0).1 ht.2 hgt hdG ct
      ((hs d hd0).2 (hgt.trans_le (ht.2.trans hM))).le hr).elim

#print axioms continuous_pinned

end
end VortexM2.Probe
