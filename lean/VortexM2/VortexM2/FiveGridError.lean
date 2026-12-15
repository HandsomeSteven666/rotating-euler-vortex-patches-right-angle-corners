import VortexM2.FiveGridKernel
import VortexM2.FiveTone

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

abbrev big : ℝ := 1000000000000000

theorem sample_mul (n i : ℕ) :
    |scale*Real.sin (n*node i) - sample (n*i)| ≤ 20000 := by
  simpa only [node,Nat.cast_mul,mul_assoc] using sample_le (n*i)

theorem sample_delta (n i j : ℕ) (hi : i ≤ 24) :
    |scale*Real.sin (n*(node j - node i)) - sample (n*(j+48-i))| ≤ 20000 := by
  have h := sample_mul n (j+48-i)
  have he : (n:ℝ)*node (j+48-i) = n*(node j-node i)+n*(2*Real.pi) := by
    unfold node pitch
    rw [Nat.cast_sub (by omega : i ≤ j+48),Nat.cast_add]
    push_cast
    ring
  rwa [he,Real.sin_add_nat_mul_two_pi] at h

theorem single_term (n i j : ℕ) (hn : n ≤ 8) (hi : i ≤ 24) :
    big * wave n (node i) (node j) ≤ (term n i j:ℝ) + 100000000000 := by
  have h₁ := sample_mul n (2*i)
  rw [show node (2*i) = 2*node i by unfold node;push_cast;ring] at h₁
  have h₂ := sample_mul n i
  have h₃ := sample_mul n (j+i)
  rw [show node (j+i) = node j+node i by unfold node;push_cast;ring] at h₃
  have h₄ := sample_delta n i j hi
  have h₅ := sample_mul n j
  have hh : ((digits n).a:ℝ) + (digits n).b + 2*(digits n).c + (digits n).e ≤ 4000000 := by
    exact_mod_cast weight_sum n hn
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (Nat.cast_nonneg (α := ℝ) (digits n).a)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 (Nat.cast_nonneg (α := ℝ) (digits n).b)
  have hc := mul_le_mul_of_nonneg_left (add_le_add (abs_le.mp h₃).1 (abs_le.mp h₄).1)
    (Nat.cast_nonneg (α := ℝ) (digits n).c)
  have he := mul_le_mul_of_nonneg_left (abs_le.mp h₅).2 (Nat.cast_nonneg (α := ℝ) (digits n).e)
  unfold scale at ha hb hc he
  simp only [wave,tone,unit,term,big]
  push_cast
  linarith only [ha,hb,hc,he,hh]

theorem grid_total (i j : ℕ) :
    (tally i j:ℝ) = -962520*130899*1000*i + 31900*130900*1000*j +
      72900*sample i + 102060*sample j + ∑ n ∈ Finset.range 9, (term n i j:ℝ) := by
  have h0 : term 0 i j = 0 := by simp [term,digits]
  simp only [tally,Finset.sum_range_succ,Finset.sum_range_zero,h0]
  push_cast
  ring

theorem sum_waves (i j : ℕ) (hi : i ≤ 24) :
    big * partialSum (fun n => wave n (node i) (node j)) ≤
      (∑ n ∈ Finset.range 9, (term n i j:ℝ)) + 900000000000 := by
  have h := Finset.sum_le_sum (s := Finset.range 9) (fun n hn =>
    single_term n i j (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at h
  rw [show (↑(9:ℕ):ℝ)*100000000000 = 900000000000 by norm_num] at h
  exact h

end
end VortexM2.Five
