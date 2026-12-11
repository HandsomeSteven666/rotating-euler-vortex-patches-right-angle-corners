import VortexM2.MissingPolarGeometry
import VortexM2.DiskPotential

open Set MeasureTheory Filter
namespace VortexM2

theorem complex_re_ne_zero_ae : ∀ᵐ z : ℂ ∂volume, z.re ≠ 0 := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod
  have he : {z : ℂ | ¬ z.re ≠ 0} =
      Complex.measurableEquivRealProd ⁻¹' ({0} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd]
  have hR : MeasurableSet ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  rw [he, ← Measure.map_apply h.measurable hR,
    h.map_eq]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({0} ×ˢ univ) = 0
  rw [Measure.prod_prod]
  simp

theorem complex_im_ne_zero_ae : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod
  have he : {z : ℂ | ¬ z.im ≠ 0} =
      Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {0}) := by
    ext z
    simp [Complex.measurableEquivRealProd]
  have hR : MeasurableSet ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) :=
    MeasurableSet.univ.prod (measurableSet_singleton _)
  rw [he, ← Measure.map_apply h.measurable hR,
    h.map_eq]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (univ ×ˢ {0}) = 0
  rw [Measure.prod_prod]
  simp

theorem integral_sign_split (f : ℂ → ℝ) (S : Set ℂ) (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (L : ℂ → ℝ) (hS : MeasurableSet S) (hL : Measurable L)
    (hS' : ∀ z, e z ∈ S ↔ z ∈ S) (hflip : ∀ z, L (e z) = -L z)
    (hnull : ∀ᵐ z : ℂ ∂volume, L z ≠ 0)
    (hf : IntegrableOn f S) :
    (∫ z in S, f z) = ∫ z in S ∩ {z | 0 < L z}, f z + f (e z) := by
  let A : Set ℂ := S ∩ {z | 0 < L z}
  let B : Set ℂ := S ∩ {z | L z < 0}
  have hA : MeasurableSet A := hS.inter (measurableSet_lt measurable_const hL)
  have hB : MeasurableSet B := hS.inter (measurableSet_lt hL measurable_const)
  let C : Set ℂ := A ∪ B
  have hu : S =ᵐ[(volume : Measure ℂ)] C := by
    filter_upwards [hnull] with z hz
    apply propext
    change z ∈ S ↔ z ∈ A ∪ B
    simp only [A,B,mem_union,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · exact Or.inr ⟨h,hlt⟩
      · exact Or.inl ⟨h,hgt⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have hAB : Disjoint A B := by
    refine disjoint_left.2 ?_
    intro z ha hb
    exact (not_lt_of_ge (show 0 ≤ L z from ha.2.le)) hb.2
  have hmem (z : ℂ) : e z ∈ B ↔ z ∈ A := by
    simp only [A,B,mem_inter_iff,mem_setOf_eq,hS' z,hflip z,neg_lt_zero]
  have he : (fun z => B.indicator f (e z)) = A.indicator (fun z => f (e z)) := by
    funext z
    by_cases h : z ∈ A
    · rw [indicator_of_mem ((hmem z).2 h), indicator_of_mem h]
    · rw [indicator_of_not_mem (fun h' => h ((hmem z).1 h')), indicator_of_not_mem h]
  have hfA := hf.mono_set (inter_subset_left : A ⊆ S)
  have hfB := hf.mono_set (inter_subset_left : B ⊆ S)
  have hi := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2
    ((integrable_indicator_iff hB).2 hfB)
  have hie : IntegrableOn (fun z => f (e z)) A := by
    change Integrable (fun z => B.indicator f (e z)) _ at hi
    rw [he, integrable_indicator_iff hA] at hi
    exact hi
  have hchange := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (B.indicator f)
  rw [he, integral_indicator hA, integral_indicator hB] at hchange
  rw [setIntegral_congr_set hu]
  change (∫ z in A ∪ B, f z) = _
  rw [setIntegral_union hAB hB hfA hfB,
    ← hchange, ← integral_add hfA hie]

theorem integrableOn_comp_of_invariant (f : ℂ → ℝ) (S : Set ℂ)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (hS : MeasurableSet S) (hS' : ∀ z, e z ∈ S ↔ z ∈ S)
    (hf : IntegrableOn f S) : IntegrableOn (fun z => f (e z)) S := by
  have hi := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2
    ((integrable_indicator_iff hS).2 hf)
  have he : (S.indicator f) ∘ e = S.indicator (fun z => f (e z)) := by
    funext z
    change S.indicator f (e z) = S.indicator (fun z => f (e z)) z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem ((hS' z).2 hz), indicator_of_mem hz]
    · rw [indicator_of_not_mem (fun h => hz ((hS' z).1 h)), indicator_of_not_mem hz]
  rw [he, integrable_indicator_iff hS] at hi
  exact hi

theorem missingDisk_integral_quadrant {G : ℝ → ℝ} (hG : Continuous G) (f : ℂ → ℝ)
    (hf : IntegrableOn f (missingDisk G)) :
    (∫ w in missingDisk G, f w) =
      ∫ w in missingDisk G ∩ firstQuadrant,
        (f w + f (-w)) + (f (Complex.conjLIE w) + f (-Complex.conjLIE w)) := by
  let S := missingDisk G
  let A : Set ℂ := S ∩ {w | 0 < w.re}
  let e := unitComplexRotation (-1 : ℂ) (by simp)
  have he (w : ℂ) : e w = -w := by
    change unitComplexRotation (-1 : ℂ) _ w = _
    rw [unitComplexRotation_apply, neg_one_mul]
  have hS : MeasurableSet S := missingDisk_measurable hG
  have hA : MeasurableSet A := hS.inter (measurableSet_lt measurable_const Complex.continuous_re.measurable)
  have heS (w : ℂ) : e w ∈ S ↔ w ∈ S := by rw [he]; exact missingDisk_neg G w
  have hcA (w : ℂ) : Complex.conjLIE w ∈ A ↔ w ∈ A := by
    change (Complex.conjLIE w ∈ missingDisk G ∧ 0 < (Complex.conjLIE w).re) ↔
      (w ∈ missingDisk G ∧ 0 < w.re)
    rw [missingDisk_conj, Complex.conjLIE_apply, Complex.conj_re]
  have hFS : IntegrableOn (fun w => f w + f (e w)) S :=
    (hf.add (integrableOn_comp_of_invariant f S e hS heS hf))
  have hF : IntegrableOn (fun w => f w + f (e w)) A := hFS.mono_set inter_subset_left
  have hr := integral_sign_split f S e Complex.re hS Complex.continuous_re.measurable heS
    (fun w => by rw [he, Complex.neg_re]) complex_re_ne_zero_ae hf
  have hi := integral_sign_split (fun w => f w + f (e w)) A Complex.conjLIE Complex.im
    hA Complex.continuous_im.measurable hcA
    (fun w => by rw [Complex.conjLIE_apply, Complex.conj_im]) complex_im_ne_zero_ae hF
  rw [hr, hi]
  have hset : A ∩ {w | 0 < w.im} = S ∩ firstQuadrant := by
    ext w
    simp [A, firstQuadrant, and_assoc]
  rw [hset]
  simp only [he, S]

#print axioms integral_sign_split
#print axioms missingDisk_integral_quadrant
end VortexM2
