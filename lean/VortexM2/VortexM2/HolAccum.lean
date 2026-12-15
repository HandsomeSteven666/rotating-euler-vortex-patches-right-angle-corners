import VortexM2.HolInterpolate

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def accum : Poly → ℕ → ℂ → ℂ
  | [], _, _ => 0
  | a::p, n, X => (a:ℂ)/((n:ℂ)+1)*X^(n+1) + accum p (n+1) X

theorem accum_real (H : Poly) (n : ℕ) (x : ℝ) :
    accum H n x = (Density.accum H n x:ℂ) := by
  induction H generalizing n with
  | nil => simp [accum,Density.accum]
  | cons a H ih => simp [accum,Density.accum,ih]

theorem accum_holo (H : Poly) (n : ℕ) (X : ℂ) : AnalyticAt ℂ (accum H n) X := by
  induction H generalizing n with
  | nil => exact analyticAt_const
  | cons a H ih => exact (analyticAt_const.mul (analyticAt_id.pow _)).add (ih _)

theorem accum_le (H : Poly) (n : ℕ) (hx : ‖X‖ ≤ 2) :
    ‖accum H n X‖ ≤ (Disk.weight H:ℝ)*2^(n+1) := by
  induction H generalizing n with
  | nil => simp [accum,Disk.weight]
  | cons a H ih =>
    have ht : ‖(a:ℂ)/((n:ℂ)+1)‖ ≤ |(a:ℝ)| := by
      rw [norm_div,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      refine div_le_self (abs_nonneg _) ?_
      refine le_trans ?_ (Complex.re_le_norm _)
      simp
    rw [accum,Disk.weight,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs,
      Int.cast_mul,Int.cast_ofNat]
    have hh : ‖(a:ℂ)/((n:ℂ)+1)*X^(n+1)‖ ≤ |(a:ℝ)| * 2^(n+1) := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (abs_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add hh (ih (n+1))).trans ?_)
    rw [pow_succ _ (n+1)]
    exact le_of_eq (by ring)

end
end VortexM2.Hol
