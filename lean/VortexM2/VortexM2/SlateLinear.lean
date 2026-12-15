import VortexM2.SlateSeries

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem tilt_le (hm : m ≤ 90) : |tilt m| ≤ 75 := by
  rw [tilt,abs_le];omega

theorem lin_le (hm : m ≤ 90) : |lin m| ≤ scale := by
  have hx : |(expInt m:ℤ)| ≤ 1000000000 := by
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ expInt m)]
    exact_mod_cast expInt_le (show m < 5625 by omega)
  rw [lin,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (tilt_le hm)
    (abs_nonneg _) (by positivity)).trans (by norm_num [scale])

theorem tilt_eq (m : ℕ) : (tilt m:ℝ) = 75 * slope (Mesh.level m) := by
  have h (z : ℕ) : ((min z m:ℕ):ℝ) * (2/75) = min (Mesh.level z) (Mesh.level m) := by
    rcases le_total z m with hh|hh
    · rw [min_eq_left hh,min_eq_left (increasing hh)];rfl
    rw [min_eq_right hh,min_eq_right (increasing hh)];rfl
  have ha := h 25
  have hb := h 40
  rw [first] at ha
  rw [second] at hb
  rw [tilt,Mesh.slope,← ha,← hb]
  unfold Mesh.level
  push_cast;ring

theorem weight_error (hm : m ≤ 90) : |unit * weight 4 (Mesh.level m) - expInt m| ≤ 451 := by
  have he : weight 4 (Mesh.level m) = Real.exp (-(m:ℝ)/75) := by
    unfold weight Mesh.level
    congr 1;push_cast;ring
  rw [he]
  exact expInt_error (by omega)

theorem lin_error (hm : m ≤ 90) :
    |(scale:ℝ) * Five.pitch * weight 4 (Mesh.level m) * slope (Mesh.level m) - lin m| ≤
      90000000000000 := by
  have ht : |(tilt m:ℝ)| ≤ 75 := by exact_mod_cast tilt_le hm
  have hp : |unit * Five.pitch - 130900000| ≤ 1000 := by
    rw [abs_le,unit]
    constructor <;> linarith only [Five.pitch_lower,Five.pitch_precise]
  have hw : |unit * weight 4 (Mesh.level m)| ≤ unit := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [unit]) (Vertical.wpos _ _).le)]
    exact mul_le_of_le_one_right (by norm_num [unit]) (weight_le _ (ground.symm.trans_le
      (increasing (Nat.zero_le _))))
  have he := mul_le_mul hp hw (abs_nonneg _) (by norm_num)
  have hf := mul_le_mul_of_nonneg_left (weight_error hm) (abs_nonneg (130900000:ℝ))
  rw [← abs_mul] at he hf
  have hg := mul_le_mul ((abs_add_le _ _).trans (add_le_add he hf)) ht
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,tilt_eq] at hg
  apply le_trans _ (hg.trans (by norm_num [unit]))
  rw [lin,Int.cast_mul,Int.cast_mul,tilt_eq]
  unfold scale unit
  push_cast
  exact le_of_eq (congrArg _ (by ring))

end
end VortexM2.Slate
