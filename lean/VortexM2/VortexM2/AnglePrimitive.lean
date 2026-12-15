import VortexM2.AngleKernel

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def radial (s y : ℝ) :=
  s*Real.log ((s^2+y^2)/2) - 2*s + 2*y*Real.arctan (s/y)

theorem radial_deriv (s : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun x => radial x y) (Real.log ((s^2+y^2)/2)) s := by
  have h : 0 < s^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hl := ((((hasDerivAt_pow 2 s).add_const (y^2)).div_const 2).log
    (by positivity : (s^2+y^2)/2 ≠ 0))
  have ha := (Real.hasDerivAt_arctan (s/y)).comp s ((hasDerivAt_id' s).div_const y)
  unfold radial
  convert ((((hasDerivAt_id' s).mul hl).sub ((hasDerivAt_id' s).const_mul 2)).add
    (ha.const_mul (2*y))) using 1
  simp only [Nat.cast_ofNat,pow_one,one_mul]
  have hv : 0 < 1 + (s/y)^2 := by positivity
  field_simp
  ring

def member (k : ℕ) (s y : ℝ) :=
  (coeff k:ℝ) * ((arg s y)^(2*k+1)).re / (2*(k:ℝ)+1)

theorem member_deriv (k : ℕ) (s y : ℝ) :
    HasDerivAt (fun x => member k x y) ((coeff k:ℝ)*((arg s y)^(2*k)).re) s := by
  have h := (((hasDerivAt_id' (s:ℂ)).add_const ((y:ℂ)*Complex.I)).pow (2*k+1)).real_of_complex
  unfold member arg
  convert ((h.const_mul (coeff k:ℝ)).div_const (2*(k:ℝ)+1)) using 1
  simp only [mul_one,Nat.add_sub_cancel,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  push_cast
  field_simp
  ring

def prim (n : ℕ) (s y : ℝ) := radial s y + ∑ k ∈ Finset.range (n+1), member k s y

theorem prim_deriv (n : ℕ) (s : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun x => prim n x y) (approx n s y) s := by
  refine (radial_deriv s hy).add ?_
  apply HasDerivAt.sum
  exact fun k _ => member_deriv k s y

theorem approx_cont (n : ℕ) (hy : y ≠ 0) : Continuous (fun s => approx n s y) := by
  have h (s : ℝ) : (s^2+y^2)/2 ≠ 0 :=
    (half_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy))).ne'
  unfold approx poly arg
  fun_prop (disch := exact h)

end
end VortexM2.Angle
