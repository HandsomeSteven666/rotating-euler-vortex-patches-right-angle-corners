import VortexM2.PanelTraceMargins

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def kernel (m : ℕ) (Y z : ℂ) :=
  Complex.exp (-(Y/m))^2 * (1+z) * ((1-z)*(Complex.log (1-z)-Y/m))

theorem kernel_real (m k : ℕ) (x y t : ℝ) (hn : 1-turn m k x ((t:ℂ)-y) ≠ 0) :
    (kernel m y (turn m k x ((t:ℂ)-y))).re =
      value (Primitive.center m k x t) (rad m y) 1 := by
  have he : Complex.exp (-((y:ℂ)/m)) = (rad m y:ℂ) := by
    rw [Primitive.rad,Complex.ofReal_exp]
    push_cast
    rfl
  have hr : (Real.log (rad m y):ℂ) = -((y:ℂ)/m) := by
    rw [Primitive.rad,Real.log_exp]
    push_cast
    rfl
  rw [kernel,value,turn_log m k x y t hn,hr,he,Complex.ofReal_one,one_mul,← turn_scale m k x y t]
  congr 1
  ring

theorem ratio_size (hm : 2 ≤ m) (k : ℕ) (hy : -10 ≤ X.im+Y.re) :
    ‖turn m k X Y‖ ≤ 243 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [turn_split,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
    abs_of_pos (Real.exp_pos _)]
  have he : -((X.im+Y.re)/m) ≤ (5:ℝ) := by
    rw [neg_le,le_div_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hy]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 5).trans (by norm_num)

theorem kernel_norm (hm : 2 ≤ m) (hy : ‖Y‖ ≤ 4) (hz : ‖z‖ ≤ 243) :
    ‖kernel m Y z‖ ≤ 2^27 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hf : ‖Y/m‖ ≤ 2 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hy]
  have hu : ‖Complex.exp (-(Y/m))‖ ≤ 9 := by
    rw [Complex.norm_exp]
    have he := (le_abs_self _).trans (Complex.abs_re_le_norm (-(Y/m)))
    rw [norm_neg] at he
    refine (Real.exp_le_exp.mpr (he.trans hf)).trans ?_
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 2).trans (by norm_num)
  have h1 : ‖1+z‖ ≤ 256 := (norm_add_le _ _).trans (by rw [norm_one];linarith only [hz])
  have h2 : ‖1-z‖ ≤ 32*8 := (norm_sub_le _ _).trans (by rw [norm_one];linarith only [hz])
  have h3 := local_gap (z:=1) (R:=4) (by norm_num : (0:ℝ)<8)
    (by rw [norm_one];constructor <;> norm_num) h2 (by norm_num) (by rw [norm_one];norm_num)
  rw [Complex.log_one,sub_zero] at h3
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h4 : ‖(1-z)*(Complex.log (1-z)-Y/m)‖ ≤ 5000 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_add]
    linarith only [h3,hl,mul_le_mul h2 hf (norm_nonneg _) (by norm_num)]
  rw [kernel,norm_mul,norm_mul (Complex.exp _ ^ 2),norm_pow]
  exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) h1 (norm_nonneg _)
    (by norm_num)) h4 (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.PanelTrace
