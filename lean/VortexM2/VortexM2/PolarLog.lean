import VortexM2.PolarUnit
import VortexM2.LogFitMatch
import Mathlib.Data.Nat.Log

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def leading (n : ℕ) := 2^n.log2

def locate (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | s+1, k =>
    let m := k + 2^s
    if 2^m ≤ n then locate n s m else locate n s k

theorem locate_eq {s : ℕ} (hn : 0 < n) (hl : k ≤ n.log2) (hu : n.log2 < k+2^s) :
    locate n s k = n.log2 := by
  induction s generalizing k with
  | zero => rw [locate];rw [pow_zero] at hu;omega
  | succ s ih =>
    rw [pow_succ] at hu
    rw [locate]
    split_ifs with h
    · exact ih ((Nat.le_log2 hn.ne').mpr h) (by omega)
    · exact ih hl ((Nat.log2_lt hn.ne').mpr (lt_of_not_ge h))

def logNat (n : ℕ) :=
  let l := locate n 12 0
  l * LogFit.logTwo + logUnit (n - 2^l) (2^l)

theorem leading_pos (n : ℕ) : 0 < leading n := by unfold leading; positivity

theorem leading_le (hn : 0 < n) : leading n ≤ n := by
  rw [leading,Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self _ hn.ne'

theorem leading_tail (n : ℕ) : n - leading n ≤ leading n := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hh
  rw [leading,Nat.log2_eq_log_two]
  omega

theorem log_eq (hn : 0 < n) :
    Real.log n = n.log2 * Real.log 2 + Real.log (1 + ((n-leading n:ℕ):ℝ) / leading n) := by
  have hp : (0:ℝ) < leading n := by exact_mod_cast leading_pos n
  have hh : Real.log (leading n) = n.log2 * Real.log 2 := by
    rw [leading,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [← hh, Nat.cast_sub (leading_le hn),sub_div,div_self hp.ne',add_sub_cancel,
    Real.log_div (by positivity) hp.ne',add_sub_cancel]

theorem log_two_mul (hn : k ≤ 4096) :
    |(k:ℝ)*Real.log 2 - ((k*LogFit.logTwo:ℕ):ℝ)/scale| ≤ 1/2^213 := by
  rw [LogFit.logTwo_eq,Nat.cast_mul,mul_div_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hk : (k:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul hk LogFit.two_error (abs_nonneg _) (by norm_num)).trans (by norm_num [scale])

set_option exponentiation.threshold 5000 in
theorem log_error (hn : 0 < n) (hm : n < 2^4096) :
    |Real.log n - (logNat n:ℝ)/scale| ≤ 1/2^212 := by
  have hh : n.log2 ≤ 4096 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_lt_of_lt_pow hn.ne' hm).le
  have he : locate n 12 0 = n.log2 := locate_eq hn (Nat.zero_le _)
    (by rw [zero_add,show (2:ℕ)^12 = 4096 by decide];exact (Nat.log2_lt hn.ne').mpr hm)
  simp only [logNat,he]
  rw [log_eq hn,Nat.cast_add,add_div,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (log_two_mul hh)
    (log_unit_error (leading_pos n) (leading_tail n))).trans (by norm_num))

end
end VortexM2.Polar
