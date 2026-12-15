import VortexM2.PlaneFitTop

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}
variable {H : Wall.Poly}
open Fine (scale scale_pos)

def factor (H : Wall.Poly) (b z t : ℝ) :=
  1/z + b + Density.endpoint H t

theorem code_eq (P : ℝ → ℝ) (H : Wall.Poly) (a b : ℝ) (hj : j < 176) :
    Density.code P H a b (zeta j) =
      a + (1 - (mellinQ P (zeta j))^2)*factor H b (zeta j) (shift (zeta j) (Real.log R)) := by
  have hp := (zeta_mem hj).1
  rw [Density.code,Bridge.polynomial,mellinQ,factor]
  field_simp
  ring

theorem reciprocal (hj : j < 176) : |1/zeta j - 1/Fine.param j| ≤ 1/2^320 := by
  have hx := (zeta_mem hj).1
  have hy := (param_mem hj).1
  have ht : 1/2^32 ≤ zeta j := (param_lower hj).trans (Fine.param_bounds hj).1
  rw [div_sub_div _ _ hx.ne' hy.ne',one_mul,mul_one,abs_div,abs_of_pos (mul_pos hx hy),
    abs_sub_comm,div_le_iff₀ (mul_pos hx hy)]
  exact (zeta_error hj).trans (le_trans (by norm_num)
    (mul_le_mul_of_nonneg_left (mul_le_mul ht (param_lower hj) (by norm_num) hx.le)
      (by positivity)))

theorem factor_close (hh : Hol.short H) (hj : j < 176) (b : ℝ) :
    |factor H b (zeta j) (shift (zeta j) (Real.log R)) -
      factor H b (Fine.param j) (top j)| ≤ 1/2^319 := by
  rw [factor,factor,add_sub_add_comm,add_sub_add_right_eq_sub]
  have he := (endpoint_diff hh (exact_top hj) (top_mem hj)).trans
    (mul_le_mul_of_nonneg_left (top_error hj) (by norm_num))
  exact (abs_add_le _ _).trans ((add_le_add (reciprocal hj) he).trans (by norm_num))

theorem factor_abs (hh : Hol.short H) (hb : |b| ≤ 100) (hj : j < 176) :
    |factor H b (Fine.param j) (top j)| ≤ 2^33 := by
  have hs : |1/Fine.param j| ≤ 2^32 := by
    rw [abs_of_pos (one_div_pos.mpr (param_mem hj).1)]
    exact (one_div_le_one_div_of_le (by norm_num) (param_lower hj)).trans (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hs hb))
    (endpoint_abs hh (top_mem hj))).trans (by norm_num))

end
end VortexM2.PlaneFit
