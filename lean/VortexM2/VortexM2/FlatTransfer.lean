import VortexM2.FlatColumn

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem transfer {ν : Measure ℝ} {A B C : ℝ → ℝ}
    (ha : Integrable A ν) (hb : AEStronglyMeasurable B ν) (hc : Integrable C ν)
    (he : ∀ᵐ s ∂ν, |A s - B s| ≤ C s) :
    Integrable B ν ∧ |(∫ s, A s ∂ν) - ∫ s, B s ∂ν| ≤ ∫ s, C s ∂ν := by
  have hf : Integrable (fun s => A s - B s) ν :=
    hc.mono' (ha.aestronglyMeasurable.sub hb) (by simpa only [Real.norm_eq_abs] using he)
  have hi : Integrable B ν := by
    refine (ha.sub hf).congr (Eventually.of_forall ?_)
    intro s
    exact sub_sub_cancel _ _
  refine ⟨hi,?_⟩
  rw [← integral_sub ha hi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae hf.norm hc (by simpa only [Real.norm_eq_abs] using he)

theorem compare (hm : 2 ≤ m) (hg : Frame P G Y) (h : Tiny d) (ht : t ∈ Icc 0 (2*d)) :
    IntervalIntegrable (fun s => column d t s (G s)) volume 0 (start d) ∧
    |(∫ s in (0:ℝ)..start d, Sector.inner m d s (G s) t) -
      ∫ s in (0:ℝ)..start d, column d t s (G s)| ≤ 1/10^12*d^2 := by
  have hp := h.mem.1
  have hh := Measure.restrict_mono (μ:=(volume : Measure ℝ))
    (Ioc_subset_Ioc_right (a:=(0:ℝ)) h.rng.2) le_rfl
  have ha := (inner_int (by omega : 1 ≤ m) (Ioc_subset_Icc_self h.angle) ht.1
    hg.meas hg.cap).mono_measure hh
  have hb := (meas_inner hg.meas hg.cap (fun p => plain d t p.1 p.2) (by
    unfold plain flatW norm2 mellinC
    fun_prop)).mono_measure hh
  obtain ⟨hi,he⟩ := price h
  have hz : ∀ᵐ s ∂volume.restrict (Ioc 0 (start d)),
      |Sector.inner m d s (G s) t - column d t s (G s)| ≤ cost d s := by
    filter_upwards [ae_mono hh (regular_ae d),ae_restrict_mem
      (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs hx
    exact column_le hm h ht hs hx.2 ⟨(hg.cap _ hs.1).1,(hg.cap _ hs.1).2.2⟩
  have hn := transfer ha hb hi.1 hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_of_le hp.le]
  rw [intervalIntegral.integral_of_le hp.le] at he
  exact ⟨hn.1,hn.2.trans he⟩

end
end VortexM2.Flat
