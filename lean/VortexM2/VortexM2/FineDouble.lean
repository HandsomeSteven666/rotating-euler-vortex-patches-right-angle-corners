import VortexM2.FineSigns
import VortexM2.FineRoots
import VortexM2.RootInterpolation

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

def arg (v : ℕ) : ℝ := 254 * ((v : ℝ) / scale) - 1

theorem cheb11 (x : ℝ) : chebEval 11 x =
    1024*x^11 - 2816*x^9 + 2816*x^7 - 1232*x^5 + 220*x^3 - 11*x := by
  simp only [chebEval]
  ring

theorem eleven_cast (v : ℕ) (hx : arg v = Real.cos x) :
    (eleven (254 * (v:ℤ) - scale) : ℝ) =
    Real.cos ((11:ℕ) * x) * (scale:ℝ)^(11:ℕ) := by
  have he : 254 * (v:ℝ) - scale = Real.cos x * scale := by
    rw [← hx, arg, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ scale_pos.ne']
  rw [← chebEval_cos, cheb11]
  unfold eleven
  push_cast
  rw [he]
  ring

theorem double_cast {w : ℤ}
    (h : (w:ℝ) = Real.cos ((n:ℝ) * x) * (scale:ℝ)^n) :
    (dbl n w : ℝ) = Real.cos (((2*n:ℕ):ℝ) * x) * (scale:ℝ)^(2*n) := by
  unfold dbl
  push_cast
  rw [h, mul_assoc (2:ℝ), Real.cos_two_mul, mul_pow, ← pow_mul, mul_comm n 2]
  ring

def trig (x : ℝ) : ℝ := Real.cos (176 * Real.arccos x)

theorem poly_cast (v : ℕ) (hv : arg v ∈ Icc (-1:ℝ) 1) :
    (poly176 v : ℝ) = trig (arg v) * (scale:ℝ)^176 := by
  have he := eleven_cast v (Real.cos_arccos hv.1 hv.2).symm
  have hh := double_cast (double_cast (double_cast (double_cast he)))
  norm_num at hh
  exact hh

end
end VortexM2.Fine
