import VortexM2.AngleMeasurable

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

theorem integral_error {f g : ℝ → ℝ} (hM : 0 ≤ M)
    (hi : Integrable f (heightMeasure M)) (hm : Measurable g)
    (h : ∀ᵐ y ∂heightMeasure M, |f y - g y| ≤ 4*fee n) :
    Integrable g (heightMeasure M) ∧
    |(∫ y, f y ∂heightMeasure M) - ∫ y, g y ∂heightMeasure M| ≤ M*(4*fee n) := by
  have hc : Integrable (fun _ : ℝ => 4*fee n) (heightMeasure M) :=
    (continuous_const.intervalIntegrable 0 M).1
  have hab : Integrable (fun y => f y-g y) (heightMeasure M) :=
    hc.mono' (hi.aestronglyMeasurable.sub hm.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using h)
  have hj : Integrable g (heightMeasure M) := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hi.sub hab
  refine ⟨hj,?_⟩
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  have h' := integral_mono_ae hab.norm hc (by simpa only [Real.norm_eq_abs] using h)
  apply (norm_integral_le_integral_norm _).trans
  apply h'.trans_eq
  rw [heightMeasure,← intervalIntegral.integral_of_le hM,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]

def reduced (n m : ℕ) (G : ℝ → ℝ) (M d t : ℝ) :=
  1/(4*Real.pi) * ∫ y, slice n m G d t y ∂heightMeasure M

theorem reduction {κ : ℝ} (n m : ℕ) (hg : Monotone G) (hc : Cap G M κ)
    (hM : M ∈ Icc 0 (9/5)) (hd : d ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 (9/5)) :
    Integrable (slice n m G d t) (heightMeasure M) ∧
    |H m G d t - reduced n m G M d t| ≤ 2*M*(1/3:ℝ)^n := by
  obtain ⟨hi,he⟩ := horizontal hg (test_int m M t (height m t) hd)
  obtain ⟨hj,hh⟩ := integral_error (n := n) hM.1 hi (measurable n m G d t) (by
    have hn : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 M) measurableSet_Ioc] with y hy h
    exact horizontal_error n m (height m t) hg hd ht ⟨h.1,h.2.trans hM.2⟩ hy.symm)
  refine ⟨hj,?_⟩
  rw [H,real_test m hg.measurable hc hd,he,reduced,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < 1/(4*Real.pi))]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(4*Real.pi))).trans
  unfold fee
  apply le_of_eq
  rw [one_div (4*Real.pi),inv_mul_eq_div,div_eq_iff (by positivity)]
  ring

#print axioms reduction

end
end VortexM2.Angle
