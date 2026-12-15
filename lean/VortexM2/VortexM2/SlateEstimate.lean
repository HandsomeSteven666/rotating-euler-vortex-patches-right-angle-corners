import VortexM2.SlateLinear

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def estimate (i j k m : ℕ) : ℤ :=
  (48-(k:ℤ))*lin m + 75*(pairInt 25 i k m + pairInt 40 j k m -
    pairInt 90 48 k m - pairInt 0 0 k m)

theorem pair_abs {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (i k : ℕ) :
    |pairInt b i k m| ≤ 48000000000000000000 :=
  (abs_add_le _ _).trans ((add_le_add (series_small hb hm (k+i)) (series_small hb hm (k+96-i))).trans
    (by norm_num))

theorem estimate_abs (i j : ℕ) (hk : k₀ ≤ 48) (hm : m ≤ 90) :
    |estimate i j k₀ m| ≤ 240*scale := by
  have h₀ := abs_le.mp (pair_abs (b:=0) (by decide) hm 0 k₀)
  have h₁ := abs_le.mp (pair_abs (b:=25) (by decide) hm i k₀)
  have h₂ := abs_le.mp (pair_abs (b:=40) (by decide) hm j k₀)
  have h₃ := abs_le.mp (pair_abs (b:=90) (by decide) hm 48 k₀)
  have he := mul_le_mul (show |48-(k₀:ℤ)| ≤ 48 by rw [abs_le];omega) (lin_le hm) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at he
  rw [estimate,abs_le]
  unfold scale at *
  omega

theorem estimate_error (hi : i ≤ 48) (hj : j ≤ 48) (hk : k₀ ≤ 48) (hm : m ≤ 90) :
    (scale:ℝ) * Mesh.sample i j k₀ m ≤ (estimate i j k₀ m:ℝ) + (scale:ℝ)/800 := by
  have h₁ := (abs_le.mp (pair_error (b:=25) (by decide) hm hi k₀)).2
  have h₂ := (abs_le.mp (pair_error (b:=40) (by decide) hm hj k₀)).2
  have h₃ := (abs_le.mp (pair_error (b:=90) (by decide) hm (show 48 ≤ 48 by decide) k₀)).1
  have h₀ := (abs_le.mp (pair_error (b:=0) (by decide) hm (show 0 ≤ 48 by decide) k₀)).1
  rw [first] at h₁
  rw [second] at h₂
  rw [Mesh.top,endpt] at h₃
  rw [ground,nzero] at h₀
  have he : (k₀:ℝ) ≤ 48 := by exact_mod_cast hk
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp (lin_error hm)).2 (sub_nonneg.mpr he)
  have hz : 2*(Real.pi-node k₀) = (48-(k₀:ℝ))*Five.pitch := by
    unfold node pitch Five.pitch;ring
  rw [Mesh.sample,score,hz,estimate]
  push_cast
  unfold Mesh.slope at hv
  push_cast at hv
  unfold unit at h₀ h₁ h₂ h₃
  linarith only [hv,h₁,h₂,h₃,h₀,Nat.cast_nonneg (α := ℝ) k₀]

end
end VortexM2.Slate
