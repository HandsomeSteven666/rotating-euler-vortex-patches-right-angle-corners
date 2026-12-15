import VortexM2.AtlasDistance
import VortexM2.ConcreteTraceLogCaps

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem exp_one : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]

theorem sinh_bound (hy : Level c Y) : ‖Complex.sinh Y‖ ≤ 180*c := by
  have hh : Real.exp 4 ≤ 81 := by
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_one 4).trans (by norm_num)
  have hd (Z : ℂ) (hz : Z ∈ Metric.closedBall (0:ℂ) 4) : ‖deriv Complex.sinh Z‖ ≤ 81 := by
    rw [Complex.deriv_sinh]
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (complex_cosh_norm_cap _).trans ((Real.exp_le_exp.mpr hz).trans hh)
  have he := (convex_closedBall (0:ℂ) (4:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=Complex.sinh) (fun _ _ => Complex.differentiableAt_sinh) hd
    (Metric.mem_closedBall_self (by norm_num)) (show Y ∈ Metric.closedBall (0:ℂ) 4 by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hy.top)
  rw [Complex.sinh_zero,sub_zero,sub_zero] at he
  linarith only [he,hy.size,norm_nonneg Y]

def weight (m : ℕ) (Y : ℂ) := Complex.exp (-(2/(m:ℂ))*Y)
def mass (m : ℕ) (Z Y : ℂ) :=
  weight m Y * (1 + Complex.sinh Y / (Complex.cosh Y-Complex.cos Z))

theorem weight_le (hm : 2 ≤ m) (hc : c ≤ Real.pi) (hy : Level c Y) : ‖weight m Y‖ ≤ 3 := by
  have hv : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : (0:ℝ)<m := by linarith only [hv]
  have hr : 2/(m:ℝ) ≤ 1 := (div_le_one hb).mpr hv
  rw [weight,Complex.norm_exp,show -(2/(m:ℂ)) = Complex.ofReal (-(2/(m:ℝ))) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  refine (Real.exp_le_exp.mpr (show -(2/(m:ℝ))*Y.re ≤ 1 from ?_)).trans exp_one
  have hh : -Y.re ≤ 1 := by linarith only [hy.real,hc,Real.pi_lt_four]
  rw [neg_mul,← mul_neg]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(m:ℝ))).trans
    (by simpa using hr)

theorem nonzero (hz : Region c Z) (hy : Level c Y) :
    Complex.cosh Y-Complex.cos Z ≠ 0 := by
  have hp := hz.phase.1
  exact norm_pos_iff.mp ((by positivity : 0 < c^2/8).trans_le
    ((distance hz hy).trans (Complex.re_le_norm _)))

end
end VortexM2.Atlas
