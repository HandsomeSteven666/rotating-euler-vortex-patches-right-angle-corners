import VortexM2.FiveCurves
import VortexM2.FiveGrid

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

variable {f : ℝ → ℝ}

theorem between (hf : Bend f k) (hy : y ∈ Icc a (a+pitch)) :
    ∃ t ∈ Icc (0:ℝ) 1, y = a+t*pitch ∧
      f y ≤ (1-t)*f a+t*f (a+pitch) + k*(t*(1-t)*pitch^2/2) := by
  let t := (y-a)/pitch
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) pitch_pos.le,(div_le_one pitch_pos).mpr (by linarith [hy.2])⟩
  have he : y = a+t*pitch := by rw [show t*pitch = y-a from div_mul_cancel₀ _ pitch_pos.ne'];ring
  have hh := (abs_le.mp (hf a (a+pitch) t ht)).2
  rw [show (1-t)*a+t*(a+pitch) = y by linarith only [he],add_sub_cancel_left] at hh
  exact ⟨t,ht,he,by linarith only [hh]⟩

theorem locate {i j : ℕ} (h : i < j) (hy : y ∈ Icc (node i) (node j)) :
    ∃ m : ℕ, i ≤ m ∧ m < j ∧ y ∈ Icc (node m) (node m + pitch) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨i,le_rfl,by omega,by rwa [← next_node]⟩
  | succ k hk ih =>
    rcases le_total y (node k) with hl|hl
    · obtain ⟨m,hm,hm',hh⟩ := ih ⟨hy.1,hl⟩
      exact ⟨m,hm,by omega,hh⟩
    exact ⟨k,by omega,by omega,hl,hy.2.trans_eq (next_node k)⟩

theorem interpolate {i : ℕ} (hi : i < 24) (hk : 0 ≤ k) (hf : Bend f k)
    (hy : y ∈ Icc (node i) Real.pi) (h : ∀ j : ℕ, i ≤ j → j ≤ 24 → f (node j) ≤ b) :
    f y ≤ b + k*(pitch^2/8) := by
  have endpt : node 24 = Real.pi := by norm_num [node,pitch]; ring
  rw [← endpt] at hy
  obtain ⟨m,hm,hm',hh⟩ := locate hi hy
  obtain ⟨t,ht,_,he⟩ := between hf hh
  have hl := mul_le_mul_of_nonneg_left (h m hm hm'.le) (sub_nonneg.mpr ht.2)
  have hr := mul_le_mul_of_nonneg_left (h (m+1) (by omega) hm') ht.1
  rw [next_node] at hr
  apply he.trans
  apply add_le_add (by linarith only [hl,hr])
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg pitch)]

theorem tiny (hk : 0 ≤ k) (hf : Bend f k) (hy : y ∈ Icc 0 pitch)
    (h0 : f 0 ≤ b) (h1 : f pitch ≤ b-c*pitch) : f y ≤ b-c*y+k*(y*pitch/2) := by
  obtain ⟨t,ht,he,hle⟩ := between hf (a := 0) (y := y) (by rwa [zero_add])
  rw [zero_add] at he hle
  apply hle.trans
  rw [he]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h1 ht.1]
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [sq_nonneg (t*pitch)]

end
end VortexM2.Five
