import VortexM2.RidgeScore
import Mathlib.Data.Real.Pi.Bounds

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem small_target (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s) (ht : 0 ≤ t) (y : ℝ) :
    target d t s y ≤ 16/s^2 := by
  have hn := (lower hd hs t y).1
  have hc : Real.exp (-t) * Real.cosh (t-y) ≤ Real.cosh y := by
    rw [Real.cosh_eq,Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,
      show -t+(t-y) = -y by ring]
    linarith only [Real.exp_le_exp.mpr (show -t + -(t-y) ≤ y by linarith)]
  have hx : Real.exp (-t) * -(Real.cos s * Real.cos d) ≤ 1 := by
    have h1 : -(Real.cos s * Real.cos d) ≤ 1 :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hsq : s^2 ≤ Real.pi^2 := pow_le_pow_left₀ hs.1.1.le hs.1.2 2
  have hz := kernelN_angular_minorant (y:=0) (s:=s) (by rw [abs_of_pos hs.1.1]; exact hs.1.2)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),kernelN,Real.cosh_zero] at hz
  rw [target,div_le_div_iff₀ hn (sq_pos_of_pos hs.1.1)]
  have hh : Real.exp (-t) * mid d t s y ≤ Real.cosh y + 1 := by
    rw [mid,sub_eq_add_neg,mul_add]
    exact add_le_add hc hx
  have he : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have ha := mul_le_mul_of_nonneg_left he hn.le
  unfold kernelN at ha ⊢
  linarith only [ha,hz,mul_le_mul_of_nonneg_right hh (sq_nonneg s),
    mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr (Real.one_le_cosh y))]

def first (s : ℝ) := 4 * Real.log s - 2 * Real.log 16

theorem first_le (m : ℕ) (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s)
    (ht : 0 ≤ t) (hy : 0 ≤ y) :
    first s ≤ Sector.weight m y * kernelW d t s y := by
  obtain ⟨hn,hm,hl⟩ := lower hd hs t y
  have hp : 0 < target d t s y := div_pos (mul_pos (Real.exp_pos _) hm) hn
  have hh := Real.log_le_log hp (small_target hd hs ht y)
  have he := Real.log_nonneg ((one_le_div (sq_pos_of_pos hs.1.1)).mpr
    (show s^2 ≤ 16 by nlinarith [hs.1.1,hs.1.2,Real.pi_lt_four]))
  have hr : first s = -2 * Real.log (16/s^2) := by
    rw [first,Real.log_div (by norm_num) (sq_pos_of_pos hs.1.1).ne',Real.log_pow]
    push_cast
    ring
  have hb : first s ≤ kernelW d t s y := by
    rw [hr]
    linarith only [hh,hl,sq_nonneg (Real.sin s * Real.sin d / mid d t s y)]
  exact (le_mul_of_le_one_left (by rw [hr];linarith only [he]) (Sector.weight_le m hy)).trans
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end
end VortexM2.Ridge
