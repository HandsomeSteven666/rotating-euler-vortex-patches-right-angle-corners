import VortexM2.FiveMaximum

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem view (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles) (t : ℝ) :
    Integrable (cols G (source d t)) phaseMeasure ∧
    H 5 G d t = 1/(4*Real.pi) * ∫ s, cols G (source d t) s ∂phaseMeasure := by
  have he := cone.cap hg
  have i := test_int 5 roof t (height 5 t) hd
  refine ⟨cols_int hg.2.measurable he i,?_⟩
  rw [H,real_test 5 hg.2.measurable he hd,block_eq hg.2.measurable he i]

theorem compare_integral {f : ℝ → ℝ} (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles)
    (hi : Integrable f phaseMeasure) (he : (∫ s, f s ∂phaseMeasure) ≤ 0)
    (h : ∀ s, Regular d s → Regular Real.pi s → G s ∈ Icc 0 roof →
      cols G peak s - cols G (probe d) s ≤ f s) :
    H 5 G Real.pi roof ≤ H 5 G d level := by
  obtain ⟨i,h₁⟩ := view Arch.full_mem hg roof
  obtain ⟨j,h₂⟩ := view hd hg level
  rw [h₁,h₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_nonpos.mp
  rw [← integral_sub i j]
  apply le_trans _ he
  apply integral_mono_ae (i.sub j) hi
  filter_upwards [regular_ae d,regular_ae Real.pi] with s hs hr
  obtain ⟨ha,hb,_⟩ := cone.cap hg s hs.1
  exact h s hs hr ⟨ha,hb⟩

/-- A single real parameter, two fixed vertical endpoints and no unknown profile. -/
def Angular : Prop := ∀ d ∈ Ioo 0 Real.pi, (∫ s in d..Real.pi, limit d s) ≤ 0

def envelope (d : ℝ) := (Ioc d Real.pi).indicator (limit d)

theorem angular (hd : d ∈ Ioc 0 Real.pi) (h : Angular) :
    Integrable (envelope d) phaseMeasure ∧ (∫ s, envelope d s ∂phaseMeasure) ≤ 0 := by
  have hi := max_int ⟨hd.1.le,hd.2⟩
  have he : Ioc d Real.pi ∩ Ioc 0 Real.pi = Ioc d Real.pi :=
    inter_eq_left.mpr (Ioc_subset_Ioc_left hd.1.le)
  refine ⟨hi.indicator measurableSet_Ioc,?_⟩
  rw [envelope,integral_indicator measurableSet_Ioc,phaseMeasure,
    Measure.restrict_restrict measurableSet_Ioc,he,← intervalIntegral.integral_of_le hd.2]
  rcases hd.2.eq_or_lt with hp|hp
  · rw [hp,intervalIntegral.integral_same]
  exact h d ⟨hd.1,hp⟩

theorem comparison (h : Angular) : Comparison level := by
  intro G hg d hd hq hz
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  apply le_trans _ hz.le
  apply compare_integral hp hg (angular hd h).1 (angular hd h).2
  intro s hs hr hx
  rw [vert_eq hp hs hr,envelope]
  rcases le_or_gt s d with he|he
  · rw [indicator_of_not_mem (show s ∉ Ioc d Real.pi from fun h => h.1.not_le he)]
    exact pre_col hp hs hr he ⟨hx.1,(hg.2 he).trans_eq hq⟩
  rw [indicator_of_mem (show s ∈ Ioc d Real.pi from ⟨he,hs.1.2⟩)]
  exact post_col hp hs hr ⟨hq.symm.trans_le (hg.2 he.le),hx.2⟩

theorem five_of_angular (h : Angular) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 5 G Ω ∧ 1/4 < Ω :=
  five_of_top (top_of_comparison inside (comparison h))

#print axioms post_col
#print axioms comparison
#print axioms five_of_angular

end
end VortexM2.Five
