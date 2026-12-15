import VortexM2.FourthBounds

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem charge (ht : t ∈ window) (hr : 0 ≤ r) :
    correction 0 t 0 0 r - correction 0 t t Real.pi r ≤
      2*((4/3)*min r 1 + 7/50) := by
  have h1 : |Real.sin r| ≤ min r 1 := le_min
    (by simpa [abs_of_nonneg hr] using (Real.abs_sin_le_abs (x := r))) (Real.abs_sin_le_one _)
  have h2 : |Real.sin (2*r)| ≤ 2*min r 1 := by
    rw [Real.sin_two_mul,abs_mul,abs_mul,abs_of_pos two_pos]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left h1 two_pos.le)
  have hh {a b u v : ℝ} (h : |a| ≤ u) (k : |b| ≤ v) : a*b ≤ u*v :=
    (le_abs_self _).trans ((abs_mul a b).trans_le
      (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)))
  have ha := tail (show Side 0 t 0 from ⟨le_rfl,wp ht,Or.inr le_rfl⟩) 0 r
  have hb := tail (show Side 0 t t from ⟨le_rfl,wp ht,Or.inl le_rfl⟩) Real.pi r
  linear_combination (norm := (ring_nf; norm_num))
    (abs_le.mp ha).2 + (abs_le.mp hb).1 + expansion t r +
    2 * hh h1 (one ht) + (1/2) * hh h2 (two ht) +
    (2/9) * hh (Real.abs_sin_le_one (3*r)) (three ht) +
    (1/8) * hh (Real.abs_sin_le_one (4*r)) (four ht)

theorem margin (ht : t ∈ window) (hr : 0 ≤ r) :
    correction 0 t 0 0 r - correction 0 t t Real.pi r <
      2*(r*rectPotential (1/2) t + Real.pi*rectJb (1/2) t) := by
  have hp : 0 < rectJb (1/2) t := by linarith only [slack ht]
  have hu := mul_lt_mul_of_pos_right Real.pi_gt_three hp
  have hv : 0 < rectPotential (1/2) t := by
    have he := Vertical.rect_pos (m := 4) (by decide) (show 0 < t by linarith [ht.1])
    rwa [show (2:ℝ)/((4:ℕ):ℝ) = 1/2 by norm_num] at he
  have h := mul_le_mul_of_nonneg_left (mixed ht) (le_min hr zero_le_one)
  have k := mul_le_mul_of_nonneg_left (slack ht).le (sub_nonneg.mpr (min_le_right r 1))
  linarith only [charge ht hr,h,k,hu,le_min hr zero_le_one,
    mul_le_mul_of_nonneg_right (min_le_left r 1) hv.le]

end
end VortexM2.Fourth
