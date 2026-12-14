import VortexM2.VerticalSection
import VortexM2.MixedContact

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Sector Source Band
noncomputable section
variable {m : ℕ} {M κ d t y : ℝ} {G : ℝ → ℝ}

def horiz (G : ℝ → ℝ) (f : Source.Field) (y : ℝ) :=
  ∫ s in (cutHeight G y)..Real.pi, f (s,y)

theorem horizontal (hg : Monotone G) {f : Source.Field} (hi : Integrable f (rect M)) :
    Integrable (horiz G f) (heightMeasure M) ∧
    block M G f = ∫ y, horiz G f y ∂heightMeasure M := by
  have hs := hi.indicator (measurableSet_heightSubgraph hg.measurable)
  have hh : (fun y => ∫ s, (heightSubgraph G).indicator f (s,y) ∂Sector.μ) = horiz G f := by
    funext y
    let A := {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
    let S := insert Real.pi A
    let r := sInf S
    have hne : S.Nonempty := ⟨_,mem_insert _ _⟩
    have h0 : 0 ∈ lowerBounds S := by
      rintro s (rfl|h)
      · exact Real.pi_pos.le
      · exact h.1.1.le
    have hr0 := le_csInf hne h0
    have hrπ : r ≤ Real.pi := csInf_le ⟨0,h0⟩ (mem_insert _ _)
    let F (s : ℝ) := f (s,y)
    have he : (fun s => (heightSubgraph G).indicator f (s,y)) =ᵐ[Sector.μ] (Ioc r Real.pi).indicator F := by
      have ha : ∀ᵐ s ∂Sector.μ, s ≠ r := ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc] with s hsr hs
      have hx : (s,y) ∈ heightSubgraph G ↔ s ∈ Ioc r Real.pi := by
        constructor
        · intro h
          exact ⟨lt_of_le_of_ne (csInf_le ⟨0,h0⟩ (mem_insert_of_mem _ (show s ∈ A from ⟨hs,h⟩)))
            hsr.symm,hs.2⟩
        · intro h
          obtain ⟨x,hx,hl⟩ := exists_lt_of_csInf_lt hne h.1
          rcases hx with rfl|hx
          · exact False.elim (not_lt.mpr hs.2 hl)
          exact hx.2.trans (hg hl.le)
      by_cases h : s ∈ Ioc r Real.pi
      · rw [indicator_of_mem h,indicator_of_mem (hx.mpr h)]
      · rw [indicator_of_not_mem h,indicator_of_not_mem (fun u => h (hx.mp u))]
    rw [integral_congr_ae he,integral_indicator measurableSet_Ioc]
    unfold Sector.μ
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hr0)]
    exact (intervalIntegral.integral_of_le hrπ).symm
  rw [← hh,block,← integral_indicator (measurableSet_heightSubgraph hg.measurable)]
  exact ⟨hs.integral_prod_right,integral_prod_symm _ hs⟩

def kernel (d t q s y : ℝ) := q*kernelW d t s y + pair d (t-y) s - 2
def signal (m : ℕ) (d t q : ℝ) (p : ℝ × ℝ) := weight m p.2 * kernel d t q p.1 p.2

theorem pair_int (d t M : ℝ) :
    Integrable (fun p : ℝ × ℝ => pair d (t-p.2) p.1) (rect M) := by
  have hm : Measurable (fun p : ℝ × ℝ => pair d (t-p.2) p.1) := by
    unfold pair Reflected.mass kernelN
    fun_prop
  have hn : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨hn.mono (fun y hy => ((pc d (sub_ne_zero.mpr hy.symm)).intervalIntegrable _ _).1),?_⟩
  apply (integrable_const (2*Real.pi)).congr
  filter_upwards [hn] with y hy
  change 2*Real.pi = ∫ s, ‖pair d (t-y) s‖ ∂phaseMeasure
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le]
  rcases lt_or_gt_of_ne hy with h|h
  · simp_rw [Real.norm_eq_abs,abs_of_nonneg (pair_nn _ _ (sub_pos.mpr h))]
    exact (full d (sub_pos.mpr h)).symm
  rw [← neg_sub y t]
  simp_rw [pair_odd,norm_neg,Real.norm_eq_abs,abs_of_nonneg (pair_nn _ _ (sub_pos.mpr h))]
  exact (full d (sub_pos.mpr h)).symm

theorem weight_int (m : ℕ) {f : Source.Field} (hi : Integrable f (rect M)) :
    Integrable (fun p => weight m p.2 * f p) (rect M) := by
  have hm : Measurable (fun p : ℝ × ℝ => weight m p.2) := (weight_cont m).measurable.comp measurable_snd
  refine hi.bdd_mul' hm.aestronglyMeasurable (c := 1) ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr ?_
  refine ae_of_all _ ?_
  intro s
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
    measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  exact weight_le _ hy.1.le

theorem signal_int (m : ℕ) (M t q : ℝ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (signal m d t q) (rect M) := by
  have he : signal m d t q = fun p => q*W m d t p + weight m p.2*(pair d (t-p.2) p.1-2) := by
    funext p
    unfold signal kernel W
    ring
  rw [he]
  exact ((w_int m M t hd).const_mul q).add
    (weight_int m ((pair_int d t M).sub (integrable_const 2)))

theorem signal_section (m : ℕ) (q r d : ℝ) (ht : t ≠ y) (hy : 0 < y) :
    (∫ s in r..Real.pi, signal m d t q (s,y)) =
      weight m y*(q*(width r*t + F r 0 y-F r d (t-y)) + J r d (t-y) - width r) := by
  have h := kernelW_angle_continuous d t y hy ht
  have hp := pc d (sub_ne_zero.mpr ht)
  unfold signal kernel
  dsimp only
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (((continuous_const.mul h).add hp).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add ((continuous_const.mul h).intervalIntegrable _ _)
      (hp.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,← tail_eq r d hy ht]
  unfold tail J width
  ring

#print axioms signal_int
end
end VortexM2.Vertical
