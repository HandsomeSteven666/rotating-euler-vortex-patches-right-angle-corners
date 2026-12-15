import VortexM2.ScalarHalf

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable {K L : ℝ → ℝ}

theorem pair_const (a : ℝ) (K : ℝ → ℝ) (f : WeightedBanach) :
    pair (fun s => a * K s) f = a * pair K f := by
  unfold pair
  simp_rw [mul_assoc a]
  rw [integral_const_mul]

theorem pair_add (hK : Integrable K phaseMeasure) (hL : Integrable L phaseMeasure)
    (f : WeightedBanach) :
    pair (fun s => K s + L s) f = pair K f + pair L f := by
  unfold pair
  simp_rw [add_mul]
  rw [integral_add (pair_int hK f) (pair_int hL f)]

theorem pair_sub (hK : Integrable K phaseMeasure) (hL : Integrable L phaseMeasure)
    (f : WeightedBanach) :
    pair (fun s => K s - L s) f = pair K f - pair L f := by
  unfold pair
  simp_rw [sub_mul]
  rw [integral_sub (pair_int hK f) (pair_int hL f)]

theorem pair_error {e : ℝ} (hK : Integrable K phaseMeasure) (hL : Integrable L phaseMeasure)
    (h : (∫ s, |K s - L s| ∂phaseMeasure) ≤ e) (f : WeightedBanach) :
    |pair K f - pair L f| ≤ e*‖f‖ := by
  rw [← pair_sub hK hL]
  exact (pairing (hK.sub hL) f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem pair_sum {ι : Type} [Fintype ι] {K : ι → ℝ → ℝ}
    (h : ∀ i, Integrable (K i) phaseMeasure) (f : WeightedBanach) :
    pair (fun s => ∑ i, K i s) f = ∑ i, pair (K i) f := by
  unfold pair
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => pair_int (h i) f)]

end
end VortexM2.Scalar
