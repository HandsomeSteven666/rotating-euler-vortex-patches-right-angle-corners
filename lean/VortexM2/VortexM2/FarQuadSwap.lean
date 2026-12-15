import VortexM2.FarQuadSection

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

abbrev outer := (volume : Measure ℝ).restrict (Ioc 1 2)
abbrev innerM := (volume : Measure ℝ).restrict (Ioc 0 1)

variable {G : ℝ → ℝ → ℝ}

theorem rect (hg : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ∀ ξ ∈ Icc (0:ℝ) 1, ‖G t ξ‖ ≤ b) :
    Integrable (fun p : ℝ × ℝ => G p.1 p.2) (outer.prod innerM) := by
  refine (integrable_const b).mono' hg.aestronglyMeasurable ?_
  unfold outer innerM
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ:=((volume : Measure ℝ).prod volume))
    (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact hb p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)

theorem at_node (hg : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ∀ ξ ∈ Icc (0:ℝ) 1, ‖G t ξ‖ ≤ b)
    (i : Fin 32) : Integrable (G (1+gauss32Node i)) innerM := by
  have hh : Measurable (G (1+gauss32Node i)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  refine (integrable_const b).mono' hh.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with ξ hξ
  exact hb _ (node i) _ (Ioc_subset_Icc_self hξ)

theorem swap (hg : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ∀ ξ ∈ Icc (0:ℝ) 1, ‖G t ξ‖ ≤ b)
    (hh : ∀ ξ ∈ Icc (0:ℝ) 1,
      |(∫ t in (1:ℝ)..2, G t ξ) - rule (fun t => G t ξ)| ≤ c) :
    |(∫ t in (1:ℝ)..2, ∫ ξ in (0:ℝ)..1, G t ξ) -
      rule (fun t => ∫ ξ in (0:ℝ)..1, G t ξ)| ≤ c := by
  have hi := rect hg hb
  have hn (i : Fin 32) (_ : i ∈ (Finset.univ : Finset (Fin 32))) :
      Integrable (fun ξ => gauss32Weight i * G (1+gauss32Node i) ξ) innerM :=
    (at_node hg hb i).const_mul _
  have hj : Integrable (fun ξ => rule (fun t => G t ξ)) innerM := integrable_finset_sum _ hn
  have he : rule (fun t => ∫ ξ, G t ξ ∂innerM) = ∫ ξ, rule (fun t => G t ξ) ∂innerM := by
    unfold rule
    rw [integral_finset_sum _ hn]
    simp_rw [integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  rw [integral_integral_swap (f:=G) hi,he,← integral_sub hi.integral_prod_right hj,
    ← intervalIntegral.integral_of_le zero_le_one,← Real.norm_eq_abs]
  have hx : ∀ ξ ∈ uIoc (0:ℝ) 1, ‖(∫ t, G t ξ ∂outer) - rule (fun t => G t ξ)‖ ≤ c := by
    intro ξ hξ
    rw [uIoc_of_le zero_le_one] at hξ
    have hf := hh ξ (Ioc_subset_Icc_self hξ)
    rw [Real.norm_eq_abs]
    rwa [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)] at hf
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hx

end
end VortexM2.FarQuad
