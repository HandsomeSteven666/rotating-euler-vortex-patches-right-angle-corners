import VortexM2.FourthColumn

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem select (ht : 0 ≤ t) :
    ∃ r ∈ Icc (0:ℝ) Real.pi, ∀ s ∈ Ioo (0:ℝ) Real.pi, s ≠ r →
      max 0 (col t t s) = (Ioc r Real.pi).indicator (col t t) s := by
  let A := {s : ℝ | s ∈ Ioo 0 Real.pi ∧ 0 < col t t s}
  let S := insert Real.pi A
  let r := sInf S
  have hn : S.Nonempty := ⟨_,mem_insert _ _⟩
  have hl : 0 ∈ lowerBounds S := by
    rintro x (rfl|hx)
    · exact Real.pi_pos.le
    exact hx.1.1.le
  refine ⟨r,⟨le_csInf hn hl,csInf_le ⟨0,hl⟩ (mem_insert _ _)⟩,?_⟩
  intro s hs hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hn' : col t t s ≤ 0 := le_of_not_gt fun hh =>
      h.not_le (csInf_le ⟨0,hl⟩ (mem_insert_of_mem _ (show s ∈ A from ⟨hs,hh⟩)))
    rw [max_eq_left hn',indicator_of_not_mem (show s ∉ Ioc r Real.pi from
      fun he => he.1.not_le h.le)]
  obtain ⟨x,hx,hh⟩ := exists_lt_of_csInf_lt hn h
  rcases hx with rfl|hx
  · exact (hh.not_le hs.2.le).elim
  have hp := hx.2.le.trans (whole_mono ht hx.1 hs hh.le)
  rw [max_eq_right hp,indicator_of_mem (show s ∈ Ioc r Real.pi from ⟨h,hs.2.le⟩)]

theorem dominate (ht : 0 ≤ t) (hm : Measurable G) (hc : Cap G t κ) :
    ∃ r ∈ Icc (0:ℝ) Real.pi,
      block t G (top t) ≤ ∫ s in r..Real.pi, col t t s := by
  obtain ⟨r,hr,h⟩ := select ht
  have hi := w_int 4 t t Arch.full_mem
  have hh : Integrable (col t t) phaseMeasure := by
    apply hi.integral_prod_left.congr
    filter_upwards with s
    rw [col,intervalIntegral.integral_of_le ht]
  have h1 := hh.indicator (s := Ioc r Real.pi) measurableSet_Ioc
  have h2 : (∫ s, (Ioc r Real.pi).indicator (col t t) s ∂phaseMeasure) =
      ∫ s in r..Real.pi, col t t s := by
    rw [integral_indicator measurableSet_Ioc,phaseMeasure,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hr.1),
      intervalIntegral.integral_of_le hr.2]
  refine ⟨r,hr,?_⟩
  rw [block_eq hm hc hi,← h2]
  apply integral_mono_ae (cols_int hm hc hi) h1
  have hn : ∀ᵐ s ∂phaseMeasure, s ≠ r := ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [regular_ae Real.pi,hn] with s hs hne
  have hs' : s ∈ Ioo 0 Real.pi := ⟨hs.1.1,lt_of_le_of_ne hs.1.2 hs.2.1⟩
  exact (partial_le hs' (show G s ∈ Icc 0 t from ⟨(hc _ hs.1).1,(hc _ hs.1).2.1⟩)).trans_eq
    (h _ hs' hne)

end
end VortexM2.Fourth
