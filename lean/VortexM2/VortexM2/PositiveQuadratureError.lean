import VortexM2.Gauss4Moments

open Set MeasureTheory Finset
namespace VortexM2

theorem quadrature_positive_truncation_error {ι : Type*} {J : Finset ι}
    {a b E : ℝ} {w x : ι→ℝ} {f p : ℝ→ℝ} (hab : a≤b)
    (hf : IntervalIntegrable f volume a b) (hp : IntervalIntegrable p volume a b)
    (hw : ∀ i∈J, 0≤w i) (hx : ∀ i∈J, x i∈Icc a b)
    (hweight : ∑ i∈J, w i = b-a)
    (hexact : (∫ s in a..b, p s) = ∑ i∈J, w i*p (x i))
    (hE : ∀ s∈Icc a b, |f s-p s|≤E) :
    |(∫ s in a..b, f s)-(∑ i∈J, w i*f (x i))| ≤ (b-a)*(2*E) := by
  have hi : |(∫ s in a..b, f s)-(∫ s in a..b, p s)| ≤ E*(b-a) := by
    rw [← intervalIntegral.integral_sub hf hp, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hab] at hs
    exact hE s ⟨hs.1.le,hs.2⟩
  have hq : |(∑ i∈J, w i*f (x i))-(∑ i∈J, w i*p (x i))| ≤ E*(b-a) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i∈J, |w i*f (x i)-w i*p (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈J, w i*E := by
        apply Finset.sum_le_sum
        intro i hi
        rw [←mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hE (x i) (hx i hi)) (hw i hi)
      _ = E*(b-a) := by rw [← Finset.sum_mul,hweight]; ring
  have h := abs_sub_le (∫ s in a..b, f s) (∫ s in a..b,p s) (∑ i∈J, w i*f (x i))
  rw [hexact,abs_sub_comm (∑ i∈J, w i*p (x i))] at h
  rw [hexact] at hi
  linarith

theorem quadrature_geometric_tail {a : ℕ→ℝ} {C r : ℝ} {m : ℕ}
    (hr : 0≤r) (hr' : r<1)
    (h : ∀ k, ‖a k‖ ≤ C*r^(m+k)) :
    ‖∑' k, a k‖ ≤ C*r^m/(1-r) := by
  have hsum : Summable (fun k : ℕ => (C*r^m)*r^k) :=
    (summable_geometric_of_lt_one hr hr').mul_left _
  have hb (k : ℕ) : ‖a k‖ ≤ (C*r^m)*r^k := by simpa only [pow_add,mul_assoc] using h k
  have ha : Summable (fun k => ‖a k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_mono hsum hb).trans_eq (by
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr',div_eq_mul_inv]))

#print axioms quadrature_positive_truncation_error
#print axioms quadrature_geometric_tail
end VortexM2
