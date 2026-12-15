import VortexM2.DozenHats

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def Size : Prop := ∀ i : Id, (∫ s, |v i s| ∂phaseMeasure) ≤ 41/2

theorem convex {C : ℝ} {j : Id → ℝ → ℝ} (hc : 0 ≤ C)
    (hj : ∀ i, Integrable (j i) phaseMeasure)
    (h : ∀ i, (∫ s, |j i s| ∂phaseMeasure) ≤ C) (x : ℝ) :
    (∫ s, |∑ i, hat i x * j i s| ∂phaseMeasure) ≤ C := by
  let f := fun (i : Id) s => hat i x * |j i s|
  have hf (i : Id) : Integrable (f i) phaseMeasure := (hj i).abs.const_mul (hat i x)
  have hpt (s : ℝ) : |∑ i, hat i x * j i s| ≤ ∑ i, f i s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hat_pos i x)]
  have hi := integrable_finset_sum Finset.univ (fun i _ => hf i)
  have hsum := integrable_finset_sum Finset.univ fun i _ => (hj i).const_mul (hat i x)
  refine (integral_mono hsum.abs hi hpt).trans ?_
  rw [integral_finset_sum _ (fun i _ => hf i)]
  calc
    _ ≤ ∑ i, hat i x * C := by
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h i) (hat_pos i x)
    _ ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hc (hat_sum x)

theorem size_bound (h : Size) : Mass correction.kernel (43/2-1) :=
  fun x => (convex (by norm_num : (0:ℝ) ≤ 41/2) v_int h x).trans (by norm_num)

#print axioms size_bound

end
end VortexM2.Dozen
