import VortexM2.VerticalSplice

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

theorem mult_snd {g : ℝ → ℝ} {f : Source.Field} (hg : Continuous g)
    (hi : Integrable f (rect M)) : Integrable (fun p => g p.2 * f p) (rect M) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  have h : Measurable (fun p : ℝ × ℝ => g p.2) := hg.measurable.comp measurable_snd
  refine hi.bdd_mul' h.aestronglyMeasurable (c := C) ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le h.norm measurable_const)).mpr ?_
  refine ae_of_all _ (fun _ => ?_)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
    measurableSet_Ioc] with y hy
  exact hC y (Ioc_subset_Icc_self hy)

theorem snd_int (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun p : ℝ × ℝ => g p.2) (rect M) := by
  simpa only [mul_one] using mult_snd hg (integrable_const (μ := rect M) (1:ℝ))

theorem gain_int (m : ℕ) (M t : ℝ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (fun p : ℝ × ℝ => gain m d p.1 t p.2) (rect M) := by
  have hi := ((w_int m M t hd).sub (w_int m M 0 hd)).sub
    ((snd_int M (weight_cont m)).const_mul (2*t))
  apply ((hi.const_mul (q m t)).add (weight_int m (pair_int d t M))).congr
  refine ae_of_all _ (fun p => ?_)
  simp only [Pi.add_apply,Pi.sub_apply,W,gain,logV,P,W_eq,zero_sub,logs_even]
  ring

theorem splice_int (m : ℕ) (M t : ℝ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (splice m d t) (rect M) := by
  have hg := gain_int m M t hd
  have hk : Continuous (fun y => K m t (t-y)) := (Kc m t).comp (continuous_const.sub continuous_id)
  have hi := mult_snd hk (pair_int d t M)
  exact select_int measurable_snd ((snd_int M (fc m t)).const_mul 2)
    (select_int measurable_snd ((hg.sub hi).add ((snd_int M (mc m t)).const_mul 2))
      (hg.add ((snd_int M (ec m t)).const_mul 2)))

theorem splice_pos (hm : 1 ≤ m) (ht : 0 < t) (hd : d ∈ Icc 0 Real.pi)
    (hg : Monotone G) (hc : Cap G M κ) (hp : ∀ s ∈ Ioc 0 Real.pi, 0 < G s) :
    0 < block M G (splice m d t) := by
  have hi := splice_int m M t hd
  rw [block_eq hg.measurable hc hi]
  have he : ∀ᵐ s ∂phaseMeasure, 0 < cols G (splice m d t) s := by
    filter_upwards [regular_ae d] with s hs
    obtain ⟨_,a,b⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
    exact col_pos hm ht (show reg d s from ⟨a,b⟩) (hp s hs.1)
  apply (integral_pos_iff_support_of_nonneg_ae (he.mono (fun _ hx => hx.le))
    (cols_int hg.measurable hc hi)).mpr
  have hs : (univ : Set ℝ) ≤ᵐ[phaseMeasure] Function.support (cols G (splice m d t)) :=
    he.mono (fun _ hx _ => hx.ne')
  refine lt_of_lt_of_le ?_ (measure_mono_ae hs)
  rw [phaseMeasure, Measure.restrict_apply_univ, Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr Real.pi_pos
#print axioms splice_pos

end
end VortexM2.Vertical
