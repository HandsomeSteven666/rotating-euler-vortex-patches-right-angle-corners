import VortexM2.PolarAnti

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}

def tail (n : ℕ) : ℤ := logNat (FastQ.unit * FastQ.unit + n*n) - (464 * LogFit.logTwo : ℕ)

theorem log_identity (hq : (n:ℝ) = FastQ.unit * q) :
    Real.log (1+q^2) =
      Real.log ((FastQ.unit * FastQ.unit + n*n:ℕ):ℝ) - (464:ℝ)*Real.log 2 := by
  have hp := FastQ.unit_pos
  have ht : Real.log ((FastQ.unit:ℝ)^2) = 464*Real.log 2 := by
    rw [Real.log_pow,FastQ.unit,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    push_cast
    ring
  rw [← ht,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hq,
      show (FastQ.unit:ℝ)*FastQ.unit + FastQ.unit*q*(FastQ.unit*q) =
        (FastQ.unit:ℝ)^2*(1+q^2) by ring,Real.log_mul (by positivity) (by positivity)]
  ring

theorem tail_error (hq : (n:ℝ) = FastQ.unit * q) (hu : q ≤ 2) :
    |Real.log (1+q^2) - (tail n:ℝ)/scale| ≤ 1/2^211 := by
  have hh : n ≤ FastQ.unit * 2 := by
    have he : (n:ℝ) ≤ FastQ.unit * (2:ℝ) := hq.trans_le
      (mul_le_mul_of_nonneg_left hu FastQ.unit_pos.le)
    exact_mod_cast he
  have ht : FastQ.unit*FastQ.unit + n*n < 2^4096 :=
    (Nat.add_le_add (le_refl _) (Nat.mul_le_mul hh hh)).trans_lt (by decide +kernel)
  have h₀ : 0 < FastQ.unit*FastQ.unit + n*n :=
    Nat.add_pos_left (by unfold FastQ.unit; positivity) _
  rw [log_identity hq,tail, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div,
    sub_sub_sub_comm]
  have hl := log_two_mul (show 464 ≤ 4096 by decide)
  rw [Nat.cast_ofNat] at hl
  exact (abs_sub _ _).trans ((add_le_add (log_error h₀ ht) hl).trans (by norm_num))

theorem last (h : PlaneFit.Box p u q) (hp : (P:ℝ) = radix*p)
    (hq : (n:ℝ) = FastQ.unit * q) :
    |p*(2*Real.log (1+q^2)) - decode (2*P*tail n)| ≤ 1/2^209 := by
  have he : decode (2*P*tail n) = p * (2*((tail n:ℝ)/scale)) := by
    rw [decode,full,Nat.cast_mul,Int.cast_mul,Int.cast_mul,hp,Int.cast_ofNat]
    have hb := radix_pos
    have hs := scale_pos
    field_simp
    ring
  rw [he,← mul_sub,← mul_sub, abs_mul, abs_mul,abs_of_nonneg h.center.1,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul h.center.2 (mul_le_mul_of_nonneg_left (tail_error hq h.height.2)
    (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

end
end VortexM2.Polar
