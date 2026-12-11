import VortexM2.RationalExpTaylor
import Mathlib.Data.Complex.Trigonometric

open Finset
namespace VortexM2

def realIPowerRat (n : ℕ) : ℚ :=
  if n%4=0 then 1 else if n%4=2 then -1 else 0

theorem realIPowerRat_cast (n : ℕ) : (realIPowerRat n:ℝ) = (Complex.I^n).re := by
  rw [Complex.I_pow_eq_pow_mod]
  unfold realIPowerRat
  have hh : n%4<4 := Nat.mod_lt _ (by decide)
  obtain he | he | he | he : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  all_goals norm_num [Complex.I_sq,Complex.I_pow_three,he]

def cosTaylorRat (q : ℚ) (n : ℕ) : ℚ :=
  (Finset.range n).sum fun i => realIPowerRat i*q^i/(i.factorial:ℚ)

theorem rational_cos_taylor_error {q : ℚ} (n : ℕ)
    (hq : |(q:ℝ)|/(n.succ:ℝ)≤1/2) :
    |Real.cos (q:ℝ)-(cosTaylorRat q n:ℝ)| ≤ 2*|(q:ℝ)|^n/(n.factorial:ℝ) := by
  let z := ((q:ℝ):ℂ)*Complex.I
  have hz : ‖z‖=|(q:ℝ)| := by simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have H := Complex.exp_bound' (x:=z) (n:=n) (by rw [hz]; exact hq)
  have hr := (Complex.abs_re_le_norm (Complex.exp z-∑ m∈Finset.range n, z^m/(m.factorial:ℂ))).trans H
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re, show ‖z‖=|(q:ℝ)| from hz] at hr
  have hTerms (m : ℕ) :
      (z^m/(m.factorial:ℂ)).re = ((realIPowerRat m*q^m/(m.factorial:ℚ):ℚ):ℝ) := by
    have h : z^m/(m.factorial:ℂ) =
        (((q:ℝ)^m/(m.factorial:ℝ):ℝ):ℂ)*(Complex.I^m) := by
      simp only [z,mul_pow]
      push_cast
      ring
    rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    push_cast
    rw [realIPowerRat_cast]
    ring
  have hs : (∑ m∈Finset.range n, z^m/(m.factorial:ℂ)).re =
      ∑ m∈Finset.range n, (z^m/(m.factorial:ℂ)).re := by
    exact (map_sum Complex.reAddGroupHom _ _)
  rw [hs] at hr
  simp_rw [hTerms,←Rat.cast_sum] at hr
  simpa only [cosTaylorRat,mul_div_assoc, mul_comm] using hr

#print axioms rational_cos_taylor_error
end VortexM2
