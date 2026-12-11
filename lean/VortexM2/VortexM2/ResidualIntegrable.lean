import VortexM2.LogSingular

open MeasureTheory Set Filter
namespace VortexM2

private theorem dplus_region {d t a b M : ℝ} {Y : ℝ} (hab : a ≤ b)
    (hM : 0 ≤ M) (hdist : ∀ y ∈ Ioc (0:ℝ) Y, |t-y| ≤ M)
    (harg : ∀ s ∈ Ioc a b, |s-d| ≤ Real.pi) :
    IntegrableOn (fun p : ℝ × ℝ => Real.log (kernelN (p.1-d) (t-p.2)))
      (Ioc a b ×ˢ Ioc (0:ℝ) Y) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  unfold IntegrableOn
  rw [← Measure.prod_restrict]
  exact kernelN_shift_rectangle_integrable hab hM
    (measurable_const.sub measurable_snd) harg (fun _ _ y hy => hdist y hy)

theorem Dplus_log_rectangle {d t Y : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi)
    (ht : 0 ≤ t) (hY : 0 ≤ Y) :
    Integrable (fun p : ℝ × ℝ => Real.log (kernelDplus d t p.1 p.2))
      (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod ((volume : Measure ℝ).restrict (Ioc 0 Y))) := by
  let b := Real.pi-d
  have hb : 0 ≤ b := sub_nonneg.mpr hdπ
  have hbπ : b ≤ Real.pi := sub_le_self _ hd0
  have hM : 0 ≤ t+Y := add_nonneg ht hY
  have hdist (y : ℝ) (hy : y ∈ Ioc (0:ℝ) Y) : |t-y| ≤ t+Y :=
    abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hl := dplus_region (d := -d) hb hM hdist (fun s hs => abs_le.mpr
    ⟨by linarith [hs.1, Real.pi_pos], by have h := hs.2; dsimp [b] at h; linarith⟩)
  have hr := dplus_region (a := b) (b := Real.pi) (d := 2*Real.pi-d)
    hbπ hM hdist (fun s hs => abs_le.mpr
    ⟨by have h := hs.1; dsimp [b] at h; linarith, by linarith [hs.2, Real.pi_pos]⟩)
  have hl' : IntegrableOn (fun p : ℝ × ℝ => Real.log (kernelDplus d t p.1 p.2))
      (Ioc 0 b ×ˢ Ioc (0:ℝ) Y) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [kernelDplus, kernelN, sub_neg_eq_add] using hl
  have he (s : ℝ) : s - (2*Real.pi-d) = (s+d)-2*Real.pi := by ring
  have hr' : IntegrableOn (fun p : ℝ × ℝ => Real.log (kernelDplus d t p.1 p.2))
      (Ioc b Real.pi ×ˢ Ioc (0:ℝ) Y) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [he, kernelDplus, kernelN, Real.cos_sub_two_pi] using hr
  have h := hl'.union hr'
  rw [← union_prod, Ioc_union_Ioc_eq_Ioc hb hbπ] at h
  unfold IntegrableOn at h
  rw [Measure.prod_restrict]
  exact h

theorem kernelW_rectangle_integrable {d t Y : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi)
    (ht : 0 ≤ t) (hY : 0 ≤ Y) :
    Integrable (fun p : ℝ × ℝ => kernelW d t p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod ((volume : Measure ℝ).restrict (Ioc 0 Y))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Y)
  have hb (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) : |s| ≤ Real.pi := by simpa [abs_of_pos hs.1] using hs.2
  have hN : Integrable (fun p : ℝ × ℝ => Real.log (kernelN p.1 p.2)) (μ.prod ν) := by
    simpa only [sub_zero] using kernelN_shift_rectangle_integrable
      (g := Prod.snd) (d := 0) (a := 0) (b := Real.pi) (M := Y) (Y := Y)
      Real.pi_pos.le hY measurable_snd (fun s hs => by simpa using hb s hs)
      (fun _ _ y hy => by change |y| ≤ Y; simpa only [abs_of_pos hy.1] using hy.2)
  have hm : Integrable (fun p : ℝ × ℝ => Real.log (kernelDminus d t p.1 p.2)) (μ.prod ν) := by
    exact kernelN_shift_rectangle_integrable Real.pi_pos.le (add_nonneg ht hY)
      (measurable_const.sub measurable_snd)
      (fun s hs => abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun _ _ y hy => abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hp := Dplus_log_rectangle hd0 hdπ ht hY
  unfold kernelW
  exact (((integrable_const (2*t)).add (hN.const_mul 2)).sub hm).sub hp

theorem kernelCorrected_weighted_rectangle {d t Y : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi)
    (ht : 0 ≤ t) (hY : 0 ≤ Y) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.2)*kernelCorrected d t p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod ((volume : Measure ℝ).restrict (Ioc 0 Y))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Y)
  let e : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)
  have he : Measurable e := Real.continuous_exp.measurable.comp measurable_snd.neg
  have hbb : ∀ᵐ p ∂μ.prod ν, ‖e p‖ ≤ (1:ℝ) := by
    have hy := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Y) measurableSet_Ioc
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le he.norm measurable_const)).mpr ?_
    refine ae_of_all _ ?_
    intro s
    filter_upwards [hy] with y hy
    change ‖Real.exp (-y)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [hy.1])
  have hW := (kernelW_rectangle_integrable hd0 hdπ ht hY).bdd_mul' he.aestronglyMeasurable hbb
  have hU := (angular_integrand_rectangle_integrable (M := Y)).const_mul (2*correctionH t)
  have heq : (fun p : ℝ × ℝ => Real.exp (-p.2)*kernelCorrected d t p.1 p.2) =
      (fun p : ℝ × ℝ => e p*kernelW d t p.1 p.2 -
        (2*correctionH t)*(Real.exp (-p.2)*kernelU p.1 p.2)) := by
    funext p
    simp only [kernelCorrected, e]
    ring
  rw [heq]
  exact hW.sub hU

theorem corrected_subgraph_fubini {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y) :
    IntervalIntegrable (fun s => ∫ y in (0:ℝ)..G s,
      Real.exp (-y)*kernelCorrected d t s y) volume 0 Real.pi ∧
    (∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..G s, Real.exp (-y)*kernelCorrected d t s y) =
      ∫ y in (0:ℝ)..Y, ∫ s in (0:ℝ)..Real.pi,
        {s : ℝ | y ≤ G s}.indicator (fun s => Real.exp (-y)*kernelCorrected d t s y) s := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Y)
  let f : ℝ → ℝ → ℝ := fun s y => Real.exp (-y)*kernelCorrected d t s y
  let K : Set (ℝ × ℝ) := {p | p.2 ≤ G p.1}
  let J := K.indicator (Function.uncurry f)
  have hK : MeasurableSet K := measurableSet_le measurable_snd (hG.comp measurable_fst)
  have hi : Integrable J (μ.prod ν) := (kernelCorrected_weighted_rectangle hd0 hdπ ht hY).indicator hK
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have he : (fun s => ∫ y, J (s,y) ∂ν) =ᵐ[μ] (fun s => ∫ y in (0:ℝ)..G s, f s y) := by
    filter_upwards [hmem] with s hs
    have hset : (Iic (G s) ∩ Ioc 0 Y : Set ℝ) = Ioc 0 (G s) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hyG,hy0,_⟩ => ⟨hy0,hyG⟩,
        fun ⟨hy0,hyG⟩ => ⟨hyG,hy0,hyG.trans (hcap s hs)⟩⟩
    change (∫ y, (Iic (G s)).indicator (f s) y ∂ν) = _
    rw [integral_indicator measurableSet_Iic, intervalIntegral.integral_of_le (h0 s hs)]
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Iic, hset]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact hi.integral_prod_left.congr he
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hY]
  change (∫ s, (∫ y in (0:ℝ)..G s,f s y) ∂μ) = _
  rw [← integral_congr_ae he, integral_integral_swap (f := fun s y => J (s,y)) hi]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rfl

end VortexM2
#print axioms VortexM2.kernelW_rectangle_integrable

#print axioms VortexM2.kernelCorrected_weighted_rectangle

#print axioms VortexM2.corrected_subgraph_fubini
