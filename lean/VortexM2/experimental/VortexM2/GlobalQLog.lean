import VortexM2.GlobalQLocal

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def readLog (n : ℕ) := (Polar.logNat n:ℝ)/scale - Real.log scale

theorem read_error (hs : 0 < s) (hu : s ≤ 8) (hn : |(n:ℝ)/scale-s| ≤ 4*tol*s) :
    |Real.log s - readLog n| ≤ 9*tol := by
  have hp := positive hs hn
  have hv : (0:ℝ) < n := pos_of_mul_pos_left
    (show 0 < (n:ℝ) * (scale:ℝ)⁻¹ by rwa [← div_eq_mul_inv]) (by positivity)
  have hl : 0 < n := by exact_mod_cast hv
  have hh : (n:ℝ)/scale ≤ 16 := by
    linarith only [hu,(abs_le.mp hn).2,mul_le_mul_of_nonneg_right ts hs.le]
  have hm : n ≤ 16*scale := by exact_mod_cast (div_le_iff₀ scale_pos).mp hh
  have he := Polar.log_error hl (hm.trans_lt (by decide +kernel))
  have hr := relative hs (mul_nonneg (by norm_num) tp.le : 0 ≤ 4*tol)
    (by linarith only [ts]) hn
  rw [abs_sub_comm] at he
  rw [abs_sub_comm,readLog]
  refine (abs_sub_le _ (Real.log ((n:ℝ)/scale)) _).trans ?_
  rw [Real.log_div hv.ne' scale_pos.ne',sub_sub_sub_cancel_right]
  rw [Real.log_div hv.ne' scale_pos.ne'] at hr
  exact (add_le_add he hr).trans (by norm_num [tol])

theorem other_close (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |(other n:ℝ)/scale - (2*Real.pi-s)| ≤ 4*tol*(2*Real.pi-s) := by
  have h₀ := mul_le_mul_of_nonneg_right ts hs.1.le
  have h₁ := hs.2.trans Real.pi_lt_four.le
  have h₂ := abs_le.mp pic_bound
  have h₃ := abs_le.mp hn
  have hh : (n:ℝ)/scale ≤ 2*((pic:ℝ)/scale) := by
    linarith only [h₀,h₁,h₂.1,h₃.2,Real.pi_gt_three,ts]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right scale_pos] at hh
  rw [other,Nat.cast_sub (by exact_mod_cast hh : n ≤ 2*pic),Nat.cast_mul,Nat.cast_ofNat,
    sub_div,mul_div_assoc,abs_le]
  have ht := mul_le_mul_of_nonneg_left h₁ tp.le
  have hu := mul_le_mul_of_nonneg_left Real.pi_gt_three.le tp.le
  constructor <;> linarith only [h₂,h₃,ht,hu,tp.le]

theorem main_close (hs : 0 < s) (hn : Close s n) : |(n:ℝ)/scale - s| ≤ 4*tol*s :=
  hn.trans (by linarith only [mul_pos tp hs])

end
end VortexM2.GlobalQ
