import VortexM2.CandidateBounds

namespace VortexM2

noncomputable section

def bernBasis (n j : ℕ) (z : ℝ) : ℝ :=
  (n.choose j : ℝ) * z^j * (1-z)^(n-j)

theorem bernBasis_nonneg (n j : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ bernBasis n j z := by
  unfold bernBasis
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)) (pow_nonneg (sub_nonneg.mpr h1) _)

theorem bernBasis_sum (n : ℕ) (z : ℝ) :
    (Finset.range (n+1)).sum (fun j => bernBasis n j z) = 1 := by
  have h := add_pow z (1-z) n
  rw [show z + (1-z) = (1 : ℝ) by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  simp only [bernBasis]
  ring

/-- A sound enclosure from exact Bernstein coefficients. Coefficients can be
generated externally, but their identity with the target polynomial is a
separate proof obligation, not a trusted parser or a native computation. -/
theorem bernstein_convex_enclosure (n : ℕ) (b : ℕ → ℝ) {l u z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hlo : ∀ j < n+1, l ≤ b j) (hhi : ∀ j < n+1, b j ≤ u) :
    l ≤ (Finset.range (n+1)).sum (fun j => b j * bernBasis n j z) ∧
    (Finset.range (n+1)).sum (fun j => b j * bernBasis n j z) ≤ u := by
  constructor
  · have h := Finset.sum_le_sum (s := Finset.range (n+1))
      (fun j hj => mul_le_mul_of_nonneg_right (hlo j (Finset.mem_range.mp hj)) (bernBasis_nonneg n j hz0 hz1))
    simpa only [← Finset.mul_sum, bernBasis_sum, mul_one] using h
  · have h := Finset.sum_le_sum (s := Finset.range (n+1))
      (fun j hj => mul_le_mul_of_nonneg_right (hhi j (Finset.mem_range.mp hj)) (bernBasis_nonneg n j hz0 hz1))
    simpa only [← Finset.mul_sum, bernBasis_sum, mul_one] using h

/-- Conversion of a monomial of degree at most n into Bernstein form. -/
theorem power_in_bernstein (n p : ℕ) (hp : p ≤ n) (z : ℝ) :
    (Finset.range (n+1)).sum
      (fun j => ((j.choose p : ℝ)/(n.choose p : ℝ))*bernBasis n j z) = z^p := by
  have hlen : n+1 = p + (n-p+1) := by omega
  let f : ℕ → ℝ := fun j => ((j.choose p : ℝ)/(n.choose p : ℝ))*bernBasis n j z
  change (Finset.range (n+1)).sum f = _
  rw [hlen, Finset.sum_range_add]
  have hzero : (Finset.range p).sum f = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hzero, zero_add]
  have hn : (n.choose p : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.choose_pos hp))
  have hshift : ∀ j ∈ Finset.range (n-p+1),
      f (p+j) = z^p * bernBasis (n-p) j z := by
    intro j hj
    have hnj : p+j ≤ n := by
      have hj' := Finset.mem_range.mp hj
      omega
    have hpk : p ≤ p+j := Nat.le_add_right _ _
    have hc := Nat.choose_mul hnj hpk
    have hc' : (n.choose (p+j) : ℝ) * ((p+j).choose p : ℝ) =
        (n.choose p : ℝ)*((n-p).choose j : ℝ) := by
      simpa using (show ((n.choose (p+j) * (p+j).choose p : ℕ) : ℝ) =
        ((n.choose p * (n-p).choose (p+j-p) : ℕ) : ℝ) from congrArg (fun k : ℕ => (k : ℝ)) hc)
    have hpow : n-(p+j)=n-p-j := by omega
    unfold f bernBasis
    rw [hpow, pow_add]
    field_simp
    linear_combination (z^p*z^j*(1-z)^(n-p-j))*hc'
  rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, bernBasis_sum, mul_one]

theorem power_combination_in_bernstein (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    (Finset.range (n+1)).sum
      (fun j => ((Finset.range (n+1)).sum
        (fun p => a p * ((j.choose p : ℝ)/(n.choose p : ℝ)))) * bernBasis n j z) =
    (Finset.range (n+1)).sum (fun p => a p * z^p) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mul_sum, power_in_bernstein n p (by have h := Finset.mem_range.mp hp; omega)]

end
end VortexM2
#print axioms VortexM2.bernstein_convex_enclosure

#print axioms VortexM2.power_combination_in_bernstein
