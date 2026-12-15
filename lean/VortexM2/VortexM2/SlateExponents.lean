import VortexM2.SlateProgression

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem expInt_error (h : n < 5625) :
    |unit * Real.exp (-(n:ℝ)/75) - expInt n| ≤ 451 := by
  let i := n/75
  let j := n%75
  have hi : i < 75 := by unfold i;omega
  have hj : j < 75 := by unfold j;omega
  have h₁ := progression intTab_ok zero_le_one int_ratio hi
  have h₂ := progression fracTab_ok (by norm_num : (0:ℝ) ≤ 1/75) frac_ratio hj
  have h₃ : |Real.exp (-(j:ℝ)*(1/75))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have h₄ : |(extract intTab i:ℝ)| ≤ unit := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold unit
    exact_mod_cast intTab_ok.2.1 ⟨_,hi⟩
  have ha := mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)
  have hb := mul_le_mul h₄ h₂ (abs_nonneg _) (by norm_num [unit])
  rw [← abs_mul,abs_le] at ha hb
  have hc := divide (extract intTab i * extract fracTab j) 1000000000 (by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat,abs_le] at hc
  have hv : (j:ℝ)+75*i = n := by exact_mod_cast Nat.mod_add_div n 75
  have hi' : (i:ℝ) < 75 := by exact_mod_cast hi
  have hj' : (j:ℝ) < 75 := by exact_mod_cast hj
  rw [show -(n:ℝ)/75 = -(i:ℝ)*1 + -(j:ℝ)*(1/75) by rw [←hv];ring, Real.exp_add,abs_le]
  unfold expInt
  unfold unit at ha hb ⊢
  dsimp only [i,j] at ha hb hc hi' hj' ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hi',hj']

theorem code_le {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (hn : n ≤ 24) :
    code b m n < 5625 := by
  unfold code
  have h := Nat.mul_le_mul (show 2*n ≤ 48 by omega) (show b-m+(m-b) ≤ 90 by omega)
  omega

theorem wave_eq (b m n : ℕ) :
    wave (level b) (level m) n = Real.exp (-((code b m n:ℕ):ℝ)/75) := by
  rw [wave,weight,decay,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  unfold Mesh.level code
  rcases le_total m b with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,abs_of_nonneg
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)))]
    push_cast [h];ring
  rw [Nat.sub_eq_zero_of_le h,zero_add,abs_of_nonpos
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)))]
  push_cast [h];ring

end
end VortexM2.Slate
