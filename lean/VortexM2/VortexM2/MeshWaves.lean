import VortexM2.MeshChord

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def factor (n : ℕ) := (2/(n:ℝ)^2) * ((n:ℝ)+1/2)^2 * (1/5625)
def wave (d y : ℝ) (n : ℕ) := weight 4 y * decay (d-y)^n

theorem wave_chord (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (hs : Five.Side l u d) (hn : n ≤ 24) :
    |wave d y n - mix t (wave d l n) (wave d u n)| ≤
      ((n:ℝ)+1/2)^2 * wave d y n * (1/5625) := by
  have he : y ∈ Icc l u :=
    hy ▸ mix_mem ht (left_mem_Icc.mpr hs.2.1) (right_mem_Icc.mpr hs.2.1)
  obtain ⟨z,hz,hv⟩ : ∃ z : ℝ, |z| = 1 ∧ ∀ x ∈ Icc l u, -|d-x| = z*(x-d) := by
    rcases hs.2.2 with h|h
    · exact ⟨1,abs_one,Five.before h⟩
    exact ⟨-1,by norm_num,Five.beyond h⟩
  apply exp_chord (G := fun x => wave d x n) (c := n*z-1/2) ht hg hy
  · intro x hx
    rw [wave,wave,weight_ratio x y,decay,decay,hv x hx,hv y he,← Real.exp_nat_mul,← Real.exp_nat_mul]
    simp only [weight,← Real.exp_add]
    congr 1;ring
  · exact mul_nonneg (Vertical.wpos _ _).le (pow_nonneg (Real.exp_pos _).le _)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul,hz,abs_of_nonneg (Nat.cast_nonneg n),mul_one,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have : (n:ℝ) ≤ 24 := by exact_mod_cast hn
  linarith only [this]

theorem wave_error (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (hs : Five.Side l u d) (a r : ℝ) :
    |weight 4 y * modes a r (d-y) -
      mix t (weight 4 l * modes a r (d-l)) (weight 4 u * modes a r (d-u))| ≤
        amplitude factor d y := by
  have he (x : ℝ) : weight 4 x * modes a r (d-x) =
      sum24 (fun n => freq n a r * wave d x n) := by
    unfold modes mode sum24 wave
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [he,he,he]
  unfold mix amplitude sum24
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hn : i+1 ≤ 24 := Finset.mem_range.mp hi
  have hh := wave_chord ht hg hy hs hn
  have hp := mul_le_mul (Five.freq_le (i+1) a r) hh (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  refine le_trans ?_ (hp.trans_eq ?_)
  · exact le_of_eq (congrArg _ (by unfold mix;ring))
  · unfold factor wave;ring

theorem coeff_sum : sum24 (fun n => factor n * (1/(n:ℝ))) ≤ 21/10000 := by
  have h : (∑ n ∈ Finset.range 24,
      2/((n+1:ℕ):ℚ)^2 * (((n+1:ℕ):ℚ)+1/2)^2 * (1/5625) * (1/((n+1:ℕ):ℚ))) ≤
        21/10000 := by decide +kernel
  have g := (Rat.cast_le (K := ℝ)).mpr h
  unfold sum24 factor
  push_cast at g ⊢
  exact g

end
end VortexM2.Mesh
