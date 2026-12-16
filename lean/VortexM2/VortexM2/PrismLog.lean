import VortexM2.PrismSeries

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Polar

/-- Only eight comparisons are needed up to 256 bits. -/
def logNat (n : ℕ) :=
  let j := locate n 8 0
  j * anchor 256 + mantissa (n-2^j) (2^j)

theorem log_error (hn : 0 < n) (hm : n < 2^256) :
    |Real.log n - (logNat n:ℝ)/unit| ≤ 2048/(unit:ℝ) := by
  have hh : n.log2 < 256 := (Nat.log2_lt hn.ne').mpr hm
  have he : locate n 8 0 = n.log2 := locate_eq hn (Nat.zero_le _) (by norm_num; exact hh)
  have hl : |Real.log 2 - (anchor 256:ℝ)/unit| ≤ 2/(unit:ℝ) := by
    have h := anchor_error (k:=256) le_rfl
    rw [show 1+fraction 256 = 2 by norm_num [fraction]] at h
    exact h
  have hv : (n.log2:ℝ) ≤ 256 := by exact_mod_cast hh.le
  simp only [logNat,he]
  rw [log_eq hn,Nat.cast_add,Nat.cast_mul,add_div,add_sub_add_comm,mul_div_assoc,
    ← mul_sub]
  have ht : |(n.log2:ℝ)*(Real.log 2 - (anchor 256:ℝ)/unit)| ≤ 256*(2/(unit:ℝ)) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hv hl (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add ht
    (mantissa_error (leading_pos n) (leading_tail n))).trans (by norm_num [unit]))

end
end VortexM2.Prism
