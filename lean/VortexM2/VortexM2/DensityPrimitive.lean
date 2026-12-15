import VortexM2.DensityResult

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

def accum : Poly → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | a::p, n, x => (a:ℝ)/((n:ℝ)+1)*x^(n+1) + accum p (n+1) x

theorem accum_deriv (H : Poly) (n : ℕ) (x : ℝ) :
    HasDerivAt (accum H n) (x^n * val H x) x := by
  induction H generalizing n with
  | nil =>
    simp only [accum,val,mul_zero]
    exact hasDerivAt_const _ _
  | cons a p ih =>
    have hp : (n:ℝ)+1 ≠ 0 := by positivity
    convert ((hasDerivAt_pow (n+1) x).const_mul ((a:ℝ)/((n:ℝ)+1))).add
      (ih (n+1)) using 1
    rw [val,Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

def endpoint (H : Poly) (z : ℝ) := accum H 0 (coord z)/(88*(unit:ℝ))

theorem endpoint_deriv (H : Poly) (z : ℝ) : HasDerivAt (endpoint H) (short H z) z := by
  have hd : HasDerivAt coord 88 z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul 88).sub_const 1
  convert ((accum_deriv H 0 (coord z)).comp z hd).div_const (88*(unit:ℝ)) using 1
  have hu : (unit:ℝ) ≠ 0 := by norm_num [unit]
  rw [short,pow_zero]
  field_simp
  ring

theorem short_cont (H : Poly) : Continuous (short H) := by
  have hv : Continuous (val H) := continuous_iff_continuousAt.mpr fun z =>
    (Wall.diff_val H z).choose_spec.1.continuousAt
  exact (hv.comp (show Continuous coord by unfold coord;fun_prop)).div_const _

theorem integrated (H : Poly) (a b : ℝ) :
    (∫ z in a..b, short H z) = endpoint H b - endpoint H a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => endpoint_deriv H z)
    ((short_cont H).intervalIntegrable _ _)

end
end VortexM2.Density
