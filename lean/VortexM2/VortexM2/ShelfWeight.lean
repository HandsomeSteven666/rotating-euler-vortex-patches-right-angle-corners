import VortexM2.PrismOperators

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

def cutoff (m : ℕ) : ℝ := if m = 2 then (2:ℝ)^(-29:ℤ) else (2:ℝ)^(-20:ℤ)
abbrev Region (m : ℕ) := Ioc (0:ℝ) (cutoff m)

theorem tiny (h : d ∈ Region m) : d ∈ Ioc 0 (1/1000000) :=
  ⟨h.1,h.2.trans (by unfold cutoff;split <;> norm_num)⟩

theorem phase (h : d ∈ Region m) : d ∈ Ioc 0 Real.pi :=
  ⟨h.1,(tiny h).2.trans (by linarith only [Real.pi_gt_three])⟩

theorem large_pi : 113/100 ≤ Real.log Real.pi := by
  have he := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) Real.pi_pos)
  have hl : Real.exp 1 / Real.pi ≤ 87/100 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.exp_one_lt_d9,Real.pi_gt_d2]
  rw [Real.log_div (Real.exp_pos _).ne' Real.pi_pos.ne',Real.log_exp] at he
  linarith only [he,hl]

theorem weight2 (h : d ∈ Region 2) : 22 ≤ endpointWeight d := by
  have ht := Real.log_le_log h.1 h.2
  rw [cutoff,if_pos rfl,Real.log_zpow] at ht
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' h.1.ne']
  push_cast at ht
  linarith only [large_pi,ht,Real.log_two_gt_d9]

theorem weight3 (h : d ∈ Region 3) : 1599/100 ≤ endpointWeight d := by
  have ht := Real.log_le_log h.1 h.2
  rw [cutoff,if_neg (by decide),Real.log_zpow] at ht
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' h.1.ne']
  push_cast at ht
  linarith only [large_pi,ht,Real.log_two_gt_d9]

theorem reduction : Real.log (2/3) ≤ -(2/5) := by
  have he : Real.exp 2 ≤ (3/2)^5 := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 2).trans (by norm_num)
  have hh := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<(3/2)^5)).mpr he
  rw [Real.log_pow,Real.log_div (by norm_num) two_ne_zero] at hh
  rw [Real.log_div two_ne_zero (by norm_num)]
  push_cast at hh
  linarith only [hh]

theorem z_bound {t : ℤ} (hs : s ∈ Ioc 0 Real.pi) (he : s ≤ (2:ℝ)^t)
    (ha : 0 < a) (hh : a ≤ 1+2/5 - t*Real.log 2) :
    centerZ s ∈ Icc 0 (1/a) := by
  have hb := Real.log_le_log (Wall.arg hs).1
    ((Wall.arg hs).2.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_zpow] at hb
  refine ⟨(centerZ_range hs.1 hs.2).1.le,?_⟩
  rw [centerZ,if_neg hs.1.ne',← one_div]
  exact one_div_le_one_div_of_le ha (by linarith only [hb,reduction,hh])

end
end VortexM2.Shelf
