import VortexM2.BandSolution

/-! A monotone solution has no horizontal segment. At any observation
height, a positive interval of source heights gives genuinely partial
angular sections. All other heights contribute with the same sign. -/
open Set MeasureTheory
namespace VortexM2.Band
open Sector
noncomputable section

variable {m : ℕ} {L U G : ℝ → ℝ} {M κ y t : ℝ}

theorem cut_interior (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hy : y ∈ Ioo 0 (G (Real.pi/2))) : cutHeight G y ∈ Ioo 0 Real.pi := by
  let A := {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  let S := insert Real.pi A
  have hn : S.Nonempty := ⟨_,mem_insert _ _⟩
  have hp : 0 < κ+1 := by linarith [w.kpos]
  let ε := min Real.pi (y/(κ+1))
  have he : 0 < ε := lt_min Real.pi_pos (div_pos hy.1 hp)
  have hl : ε ∈ lowerBounds S := by
    rintro x (rfl|hx)
    · exact min_le_left _ _
    refine (min_le_right _ _).trans ((div_le_iff₀ hp).mpr ?_)
    linarith [(w.cap hg x hx.1).2.2,hx.2,hx.1.1]
  have ha : Real.pi/2 ∈ S := mem_insert_of_mem _ (show Real.pi/2 ∈ A from
    ⟨⟨half_pos Real.pi_pos,(half_lt_self Real.pi_pos).le⟩,hy.2.le⟩)
  exact ⟨he.trans_le (le_csInf hn hl),(csInf_le ⟨ε,hl⟩ ha).trans_lt (half_lt_self Real.pi_pos)⟩

theorem strict_angle (m : ℕ) (w : Cone L U M κ) (hg : G ∈ strip L U) (ht : 0 < t) :
    StrictMonoOn (fun d => H m G d t) (Icc 0 Real.pi) := by
  intro a ha b hb hab
  obtain ⟨hia,hea⟩ := layer_integral m w hg ht.le ha
  obtain ⟨hib,heb⟩ := layer_integral m w hg ht.le hb
  let F (y : ℝ) := layer m G t b y - layer m G t a y
  have hpos : 0 ≤ᵐ[heightMeasure M] F := by
    have hne : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hne,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 M) measurableSet_Ioc] with y hne hy
    obtain ⟨hr,he⟩ := layer_cut m hg.2 t y
    change 0 ≤ layer m G t b y - layer m G t a y
    rw [he,he,sub_nonneg]
    exact mul_le_mul_of_nonneg_left ((tail_mono hr hy.1 hne.symm).2 ha hb hab.le)
      (Real.exp_pos _).le
  let δ := min t (G (Real.pi/2))
  have hG := interior_height w hg (show Real.pi/2 ∈ Ioc 0 Real.pi from
    ⟨half_pos Real.pi_pos,(half_lt_self Real.pi_pos).le⟩)
  have hδ : 0 < δ := lt_min ht hG.1
  have he : Ioo 0 δ ⊆ Function.support F := by
    intro y hy
    obtain ⟨hu,hv⟩ := lt_min_iff.mp hy.2
    obtain ⟨hr,he⟩ := layer_cut m hg.2 t y
    have hm := (tail_laws hr hy.1 hu.ne').2.2 (cut_interior w hg ⟨hy.1,hv⟩) ha hb hab
    apply ne_of_gt
    unfold F
    rw [he,he,sub_pos]
    exact mul_lt_mul_of_pos_left hm (Real.exp_pos _)
  have hm : 0 < heightMeasure M (Ioo 0 δ) := by
    have hsub : Ioo 0 δ ⊆ Ioc 0 M := fun _ hy =>
      ⟨hy.1,(lt_min_iff.mp hy.2).2.le.trans hG.2⟩
    rw [heightMeasure,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hsub,
      Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr hδ
  have hs := (integral_pos_iff_support_of_nonneg_ae hpos (hib.sub hia)).mpr
    (hm.trans_le (measure_mono he))
  unfold F at hs
  rw [integral_sub hib hia,sub_pos] at hs
  change H m G a t < H m G b t
  rw [H,H,hea,heb]
  linarith only [mul_lt_mul_of_pos_left hs (by positivity : 0 < 1/(4*Real.pi))]

theorem strict_solution (w : Cone L U M κ) (hg : G ∈ strip L U) (hs : Solves m G) :
    StrictMonoOn G (Icc 0 Real.pi) := by
  intro a ha b hb hab
  have hb' : b ∈ Ioc 0 Real.pi := ⟨ha.1.trans_lt hab,hb.2⟩
  have hp := (interior_height w hg hb').1
  apply lt_of_le_of_ne (hg.2 hab.le)
  intro h
  rcases ha.1.eq_or_lt with h0|h0
  · rw [← h0] at h
    exact hp.not_le (h.symm.trans_le ((hg.1.2 0).trans_eq w.zero))
  have hl := strict_angle m w hg hp ha hb hab
  change H m G a (G b) < H m G b (G b) at hl
  rw [hs b hb',← h,hs a ⟨h0,ha.2⟩] at hl
  exact lt_irrefl _ hl

#print axioms strict_angle
#print axioms strict_solution
end
end VortexM2.Band
