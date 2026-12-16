import VortexM2.BoundaryLogBands

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem log_twice (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z)‖ ≤ 2*‖z‖ := by
  refine (Complex.norm_log_one_add_le (by linarith only [hz] : ‖z‖ < 1)).trans ?_
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2)
    (show 1/2 ≤ 1-‖z‖ by linarith only [hz])
  rw [one_div] at he
  norm_num at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_left hz (norm_nonneg z), norm_nonneg z]

theorem outer_gap (hz : 0 < ‖z‖) (hv : ‖v‖ ≤ ‖z‖/2)
    (hb : z.re < 0 → ‖v‖ < |z.im|) :
    ‖z+v‖*‖Complex.log (z+v)-Complex.log z‖ ≤ 3*‖v‖ := by
  have h : ‖v/z‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ hz]
    linarith only [hv]
  rw [small_shift (by linarith only [hv,hz] : ‖v‖ < ‖z‖) hb]
  have hm : ‖z+v‖ ≤ 3/2*‖z‖ :=
    (norm_add_le z v).trans (by linarith only [hv])
  refine (mul_le_mul hm (log_twice h) (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_div]
  exact le_of_eq (by field_simp;ring)

theorem log_gap (he : 0 < e) (hv : ‖v‖ ≤ 6*e) (hb : -10*e ≤ z.re)
    (hz : 20*e < ‖z‖) :
    ‖z+v‖*‖Complex.log (z+v)-Complex.log z‖ ≤ 18*e := by
  have hc : z.re < 0 → ‖v‖ < |z.im| := by
    intro ht
    have ha := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg ht] at ha
    linarith only [hv,ha,hz,hb,he]
  exact (outer_gap (by linarith only [hz,he] : 0 < ‖z‖)
    (by linarith only [hv,hz,he] : ‖v‖ ≤ ‖z‖/2) hc).trans (by linarith only [hv])

end
end VortexM2.BoundaryLog
