import VortexM2.FiveCoefficients

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def tone (n : ℕ) (a b c e x z : ℝ) :=
    b * Real.sin (n*x) - a * Real.sin (n*(2*x)) + e * Real.sin (n*z)
      - c * (Real.sin (n*(z+x)) + Real.sin (n*(z-x)))

def wave (n : ℕ) (x z : ℝ) :=
  tone n (unit (digits n).a) (unit (digits n).b) (unit (digits n).c) (unit (digits n).e) x z

def finiteScore (x z : ℝ) :=
  base 0 p₀ q₀ x + base rise p₁ q₁ z + partialSum (fun n => wave n x z) + 3/1000*x

theorem tone_eq (n : ℕ) (x z : ℝ) :
    freq n 0 x * moment 0 level roof n - freq n x x * moment 0 level level n +
    (freq n 0 z * moment level roof roof n - freq n x z * moment level roof level n) =
      tone n (A n) (B n) (C n) (E n) x z := by
  simp only [freq,tone,A,B,C,E,mul_zero,Real.cos_zero,mul_add,mul_sub,
    show (n:ℝ)*(2*x) = 2*(n*x) by ring,Real.sin_two_mul,Real.sin_add,Real.sin_sub]
  ring

theorem score_eq (x z : ℝ) :
    score x z = base 0 p₀ q₀ x + base rise p₁ q₁ z +
      partialSum (fun n => tone n (A n) (B n) (C n) (E n) x z) := by
  unfold score cost trunc partialSum
  simp_rw [← tone_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem sin_error (h : |a-b| ≤ tol) (n : ℕ) :
    |a * Real.sin (n*y) - b * Real.sin (n*y)| ≤ tol*(n*|y|) := by
  rw [← sub_mul,abs_mul]
  apply mul_le_mul h _ (abs_nonneg _) (by norm_num [tol])
  simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
    (Real.abs_sin_le_abs (x := n*y))

theorem tone_le (hx : z ∈ Icc 0 x) (hn : n ≤ 8) :
    tone n (A n) (B n) (C n) (E n) x z ≤ wave n x z + 6*tol*n*x := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,tone,wave]
  obtain ⟨ha,hb,hc,he⟩ := coefficients h hn
  have hp := hx.1.trans hx.2
  have hl := abs_le.mp (sin_error (y := 2*x) ha n)
  have hr := abs_le.mp (sin_error (y := x) hb n)
  have hu := abs_le.mp (sin_error (y := z) he n)
  have h1 := abs_le.mp (sin_error (y := z+x) hc n)
  have h2 := abs_le.mp (sin_error (y := z-x) hc n)
  rw [abs_of_nonneg (mul_nonneg two_pos.le hp)] at hl
  rw [abs_of_nonneg hp] at hr
  rw [abs_of_nonneg hx.1] at hu
  rw [abs_of_nonneg (add_nonneg hx.1 hp)] at h1
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at h2
  have ht := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ tol*(n:ℝ) by unfold tol;positivity)
  unfold wave tone
  linarith only [hl.1,hr.2,hu.2,h1.1,h2.1,ht]

theorem score_le (hx : z ∈ Icc 0 x) : score x z ≤ finiteScore x z := by
  have ht := Finset.sum_le_sum (s := Finset.range 9)
    (fun n hn => tone_le hx (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at ht
  have hs : (∑ n ∈ Finset.range 9, 6*tol*(n:ℝ)) ≤ 3/1000 := by
    norm_num [tol,Finset.sum_range_succ]
  rw [score_eq,finiteScore,add_assoc (_+_) (partialSum _) (_*x)]
  exact add_le_add le_rfl (ht.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (hx.1.trans hx.2))))

end
end VortexM2.Five
