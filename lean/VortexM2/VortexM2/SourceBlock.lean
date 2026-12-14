import VortexM2.BandAngle

/-! Common product and column views of a signed source integral. The
observation height need not be positive. -/
open Set MeasureTheory Filter
namespace VortexM2.Source
open Sector Band
noncomputable section

abbrev Field := ℝ × ℝ → ℝ
abbrev rect (M : ℝ) := phaseMeasure.prod (heightMeasure M)
def cols (G : ℝ → ℝ) (f : Field) (s : ℝ) := ∫ y in (0:ℝ)..G s, f (s,y)
def block (M : ℝ) (G : ℝ → ℝ) (f : Field) := ∫ p in heightSubgraph G, f p ∂rect M
def W (m : ℕ) (d t : ℝ) (p : ℝ × ℝ) := weight m p.2*kernelW d t p.1 p.2
def V (m : ℕ) (p : ℝ × ℝ) := weight m p.2*kernelU p.1 p.2

variable {m : ℕ} {M d t κ : ℝ} {G L U : ℝ → ℝ} {f : Field}

theorem w_int (m : ℕ) (M t : ℝ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (W m d t) (rect M) := by
  have he := ((kernelWEnvelope_intervalIntegrable d |t| M).1).mul_prod
    (integrable_const (μ := heightMeasure M) (1:ℝ))
  have hm : Measurable (W m d t) := by
    unfold W weight kernelW kernelDminus kernelDplus kernelN
    fun_prop
  have ha : Measurable (kernelWEnvelope d |t| M) := by
    unfold kernelWEnvelope
    fun_prop
  refine he.mono' hm.aestronglyMeasurable ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm ((ha.comp measurable_fst).mul
    measurable_const))).mpr ?_
  filter_upwards [regular_ae d] with s hs
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
    measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,mul_one]
  exact hw hd hs le_rfl hy.1.le hy.2

theorem cols_int (hm : Measurable G) (hg : Cap G M κ)
    (hi : Integrable f (rect M)) : Integrable (cols G f) phaseMeasure := by
  have hh := (hi.indicator (measurableSet_heightSubgraph hm)).integral_prod_left
  apply hh.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc] with s hs
  obtain ⟨ha,hb,_⟩ := hg s hs
  have hset : Iic (G s) ∩ Ioc 0 M = Ioc 0 (G s) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun ⟨h,l,_⟩ => ⟨l,h⟩,fun ⟨l,h⟩ => ⟨h,l,h.trans hb⟩⟩
  change (∫ y, (Iic (G s)).indicator (fun y => f (s,y)) y ∂heightMeasure M) = cols G f s
  rw [integral_indicator measurableSet_Iic,cols,intervalIntegral.integral_of_le ha,
    heightMeasure,Measure.restrict_restrict measurableSet_Iic,hset]

theorem block_eq (hm : Measurable G) (hg : Cap G M κ) (hi : Integrable f (rect M)) :
    block M G f = ∫ s, cols G f s ∂phaseMeasure := by
  have h := fixedSubgraph_integral_eq_product hm (fun s hs => (hg s hs).1)
    (fun s hs => (hg s hs).2.1) f hi
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_indicator
    (measurableSet_heightSubgraph hm)] at h
  exact h.symm

theorem potential_eq (m : ℕ) (hm : Measurable G) (hg : Cap G M κ)
    (hd : d ∈ Icc 0 Real.pi) (t : ℝ) :
    potential m G d t = 1/(4*Real.pi)*block M G (W m d t) := by
  rw [block_eq hm hg (w_int _ _ _ hd),potential,intervalIntegral.integral_of_le Real.pi_pos.le]
  rfl

theorem flux_eq (m : ℕ) (hm : Measurable G) (hg : Cap G M κ) :
    flux m G = 1/(2*Real.pi)*block M G (V m) := by
  rw [block_eq (f := V m) hm hg (uint_rectangle _ _),flux,intervalIntegral.integral_of_le Real.pi_pos.le]
  rfl

theorem layers (m : ℕ) (hm : Measurable G) (_hg : Cap G M κ)
    (hd : d ∈ Icc 0 Real.pi) (t : ℝ) :
    Integrable (layer m G t d) (heightMeasure M) ∧
      block M G (W m d t) = ∫ y, layer m G t d y ∂heightMeasure M := by
  have hi := (w_int m M t hd).indicator (measurableSet_heightSubgraph hm)
  refine ⟨hi.integral_prod_right,?_⟩
  rw [block,← integral_indicator (measurableSet_heightSubgraph hm)]
  exact integral_prod_symm _ hi

#print axioms layers
end
end VortexM2.Source
