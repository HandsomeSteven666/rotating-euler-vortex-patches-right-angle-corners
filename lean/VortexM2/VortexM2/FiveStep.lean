import VortexM2.FiveChord

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

variable {f : ℝ → ℝ}

abbrev arc (d : ℝ) := (volume : Measure ℝ).restrict (Ioc d Real.pi)
def piece (G f : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (heightSubgraph G).indicator (fun p => f p.1)

/-- On each horizontal slice a monotone profile selects a terminal interval. -/
theorem select_tail (hd : d ≤ Real.pi) (hg : Monotone G) (f : ℝ → ℝ) (y : ℝ) :
    ∃ r ∈ Icc d Real.pi, (∫ s, piece G f (s,y) ∂arc d) = ∫ s in r..Real.pi, f s := by
  let A := {s : ℝ | s ∈ Ioc d Real.pi ∧ y ≤ G s}
  let S := insert Real.pi A
  let r := sInf S
  have hne : S.Nonempty := ⟨_,mem_insert _ _⟩
  have hl : d ∈ lowerBounds S := by
    rintro s (rfl|h)
    · exact hd
    exact h.1.1.le
  have hr := le_csInf hne hl
  have hp : r ≤ Real.pi := csInf_le ⟨d,hl⟩ (mem_insert _ _)
  refine ⟨r,⟨hr,hp⟩,?_⟩
  have he : (fun s => piece G f (s,y)) =ᵐ[arc d] (Ioc r Real.pi).indicator f := by
    have ha : ∀ᵐ s ∂arc d, s ≠ r := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc d Real.pi) measurableSet_Ioc] with s hsr hs
    have hx : (s,y) ∈ heightSubgraph G ↔ s ∈ Ioc r Real.pi := by
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne (csInf_le ⟨d,hl⟩ (mem_insert_of_mem _ (show s ∈ A from ⟨hs,h⟩)))
          hsr.symm,hs.2⟩
      · intro h
        obtain ⟨x,hx,hu⟩ := exists_lt_of_csInf_lt hne h.1
        rcases hx with rfl|hx
        · exact False.elim (not_lt.mpr hs.2 hu)
        exact hx.2.trans (hg hu.le)
    unfold piece
    by_cases h : s ∈ Ioc r Real.pi
    · rw [indicator_of_mem h,indicator_of_mem (hx.mpr h)]
    rw [indicator_of_not_mem h,indicator_of_not_mem (fun u => h (hx.mp u))]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioc,arc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hr),
    intervalIntegral.integral_of_le hp]

theorem piece_int (hg : Monotone G) (hf : Integrable f (arc d)) (a : ℝ) :
    Integrable (piece G f) ((arc d).prod (heightMeasure a)) := by
  have h := hf.mul_prod (integrable_const (μ := heightMeasure a) (1:ℝ))
  simp only [mul_one] at h
  exact h.indicator (measurableSet_heightSubgraph hg.measurable)

end
end VortexM2.Five
