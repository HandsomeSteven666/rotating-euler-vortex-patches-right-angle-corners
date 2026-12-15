import VortexM2.FoldProxy

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

variable {l : ℕ} {A B : Fin l → ℝ → ℝ} {w : Fin l → ℝ}

theorem combine (h : ∀ i, Gap (A i) (B i) z) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (hz : 0 ≤ z) :
    Gap (fun s => ∑ i, w i * A i s) (fun s => ∑ i, w i * B i s) z := by
  have ha : Integrable (fun s => ∑ i, w i * A i s) phaseMeasure :=
    integrable_finset_sum _ fun i _ => (h i).exact_int.const_mul _
  have hb : Integrable (fun s => ∑ i, w i * B i s) phaseMeasure :=
    integrable_finset_sum _ fun i _ => (h i).approx_int.const_mul _
  have hi (i : Fin l) : Integrable (fun s => w i * |A i s - B i s|) phaseMeasure :=
    ((h i).exact_int.sub (h i).approx_int).abs.const_mul (w i)
  refine ⟨ha,hb,?_⟩
  have he (s : ℝ) : |(∑ i, w i*A i s) - ∑ i, w i*B i s| ≤ ∑ i, w i*|A i s-B i s| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
  have hd : Integrable (fun s => |(∑ i, w i*A i s) - ∑ i, w i*B i s|) phaseMeasure :=
    (ha.sub hb).abs
  refine (integral_mono hd (integrable_finset_sum _ fun i _ => hi i) he).trans ?_
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine le_trans (b:=∑ i, w i * z) (Finset.sum_le_sum ?_) ?_
  · intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h i).bound (hw i)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hz hs

theorem Gap.le {A B : ℝ → ℝ} (h : Gap A B x) (hz : x ≤ z) : Gap A B z :=
  ⟨h.exact_int,h.approx_int,h.bound.trans hz⟩

theorem Gap.scale {A B : ℝ → ℝ} (h : Gap A B z) (hw : x ∈ Icc 0 1) :
    Gap (fun s => x*A s) (fun s => x*B s) z := by
  refine ⟨h.exact_int.const_mul x,h.approx_int.const_mul x,?_⟩
  simp_rw [← mul_sub,abs_mul x,abs_of_nonneg hw.1,integral_const_mul]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) hw.2).trans h.bound

end
end VortexM2.Fold
