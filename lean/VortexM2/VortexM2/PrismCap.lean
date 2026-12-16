import VortexM2.PrismRest
import VortexM2.PrismPrice

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector Exchange
variable {I : Bracket} {q : ℝ → ℝ} {J : ℝ → Bracket} {M A : ℝ}

theorem mixed_tip (d : ℝ) (hs : s ∈ Ioc 0 start2) : |Dozen.blend d s| ≤ 256 := by
  unfold Dozen.blend
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ i, Dozen.hat i d * 256) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (Dozen.hat_pos i d)]
    exact mul_le_mul_of_nonneg_left (tip_two i hs) (Dozen.hat_pos i d)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (Dozen.hat_sum d) (by norm_num : (0:ℝ)≤256)).trans_eq
    (one_mul _)

theorem solo_tip (hd : 0 < d) (hs : s ∈ Ioc 0 start3) : |Clip.single d s| ≤ 12 := by
  have he : Solo.u d ∈ Icc (0:ℝ) 1 := by
    unfold Solo.u
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [hd])⟩
  rw [Clip.single,abs_mul,abs_of_nonneg he.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) he.2).trans (tip_three hs)

theorem Columns2.holds {I : Dozen.Id → Bracket} (h : Columns2 I)
    {j : Dozen.Id} (hj : slot j d) :
    (capped start2 256 (pair (spread ∘ I) j d)).Holds (Dozen.blend d) := by
  intro s hs
  rw [← blend_pair _ hj,capped]
  by_cases hd : s ≤ start2
  · simp only [if_pos hd]
    exact abs_le.mp (mixed_tip d ⟨hs.1,hd⟩)
  simp only [if_neg hd]
  exact ⟨Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.tail i hs (lt_of_not_ge hd)).1 (Dozen.hat_pos i d),
    Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.tail i hs (lt_of_not_ge hd)).2 (Dozen.hat_pos i d)⟩

theorem Columns3.holds (h : Columns3 I) (hp : 0 < d) :
    (capped start3 12 (Exchange.single (spread I) d)).Holds (Clip.single d) := by
  intro s hs
  rw [capped]
  by_cases hd : s ≤ start3
  · simp only [if_pos hd]
    exact abs_le.mp (solo_tip hp ⟨hs.1,hd⟩)
  simp only [if_neg hd]
  have hu : 0 ≤ Solo.u d := by unfold Solo.u;positivity
  exact ⟨mul_le_mul_of_nonneg_left (h.tail hs (lt_of_not_ge hd)).1 hu,
    mul_le_mul_of_nonneg_left (h.tail hs (lt_of_not_ge hd)).2 hu⟩

end
end VortexM2.Prism
