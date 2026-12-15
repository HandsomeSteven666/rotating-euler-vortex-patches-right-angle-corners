import VortexM2.PrimitiveLog

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def rad (m : ℕ) (y : ℝ) := Real.exp (-(y/(m:ℝ)))
def root (m : ℕ) := Complex.exp (2*Real.pi*Complex.I/(m:ℂ))
def center (m k : ℕ) (s t : ℝ) := root m ^ k * mfoldPolarPoint m s t

def poly (s t y : ℝ) := Real.log 2 - (t+y) + Real.log (kernelN s (t-y))
def sq (m k : ℕ) (s t y : ℝ) :=
  (center m k s t).im^2 + (rad m y-(center m k s t).re)^2

theorem power (hm : 1 ≤ m) (y : ℝ) : (rad m y:ℂ)^m = expPolar y 0 := by
  have he : (rad m y:ℂ) = mfoldPolarPoint m 0 y := by
    apply Complex.ext <;> simp [rad,mfoldPolarPoint,polarUnit]
  rw [he,point_pow hm]

theorem dist (m k : ℕ) (s t y : ℝ) :
    sq m k s t y = ‖(rad m y:ℂ)-center m k s t‖^2 := by
  rw [sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

open Polynomial in
theorem factor (hm : 1 ≤ m) (s t y : ℝ) :
    (∏ k ∈ Finset.range m, sq m k s t y) =
      2 * Real.exp (-(t+y)) * kernelN s (t-y) := by
  have hr : IsPrimitiveRoot (root m) m := Complex.isPrimitiveRoot_exp _ (by omega)
  have he : (rad m y:ℂ)^m - (mfoldPolarPoint m s t)^m =
      ∏ k ∈ Finset.range m, ((rad m y:ℂ)-center m k s t) := by
    simpa only [center,eval_sub,eval_pow,eval_X,eval_C,eval_prod] using
      congrArg (eval (rad m y:ℂ)) (X_pow_sub_C_eq_prod hr hm
        (rfl : (mfoldPolarPoint m s t)^m = (mfoldPolarPoint m s t)^m))
  simp_rw [dist]
  rw [Finset.prod_pow,← norm_prod,← he,power hm,point_pow hm,norm_sub_rev,
    norm_sq_expPolar_sub,zero_sub,kernelN,kernelN,Real.cos_neg]

theorem pos (hm : 1 ≤ m) (hs : Real.cos s < 1) (t y : ℝ) :
    0 < ∏ k ∈ Finset.range m, sq m k s t y := by
  rw [factor hm]
  exact mul_pos (by positivity) (sub_pos.mpr (hs.trans_le (Real.one_le_cosh _)))

theorem sq_pos {k : ℕ} (hm : 1 ≤ m) (hk : k ∈ Finset.range m)
    (hs : Real.cos s < 1) (t y : ℝ) : 0 < sq m k s t y := by
  have he := Finset.prod_ne_zero_iff.mp (pos hm hs t y).ne' k hk
  exact lt_of_le_of_ne (by unfold sq;positivity) he.symm

theorem logs (hm : 1 ≤ m) (hs : Real.cos s < 1) (t y : ℝ) :
    poly s t y = ∑ k ∈ Finset.range m, Real.log (sq m k s t y) := by
  have he := congrArg Real.log (factor hm s t y)
  have hn : 0 < kernelN s (t-y) := sub_pos.mpr (hs.trans_le (Real.one_le_cosh _))
  rw [Real.log_prod,Real.log_mul (by positivity) hn.ne',
    Real.log_mul two_pos.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  · rw [he,poly]
    ring
  exact fun k hk => (sq_pos hm hk hs t y).ne'

end
end VortexM2.Primitive
