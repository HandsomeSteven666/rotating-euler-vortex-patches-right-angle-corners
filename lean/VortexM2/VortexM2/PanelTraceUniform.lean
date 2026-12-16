import VortexM2.PanelTraceReflect

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem value_le (hc : ‖c‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) : |value c r 1| ≤ 56 := by
  have h1 : ‖(r:ℂ)-c‖ ≤ 32*(1/16) := (diff_bound hr hc).trans (by norm_num)
  have h2 := local_gap (z:=1) (R:=1) (by norm_num : (0:ℝ)<1/16)
    (by rw [norm_one];constructor <;> norm_num) h1 le_rfl (by rw [norm_one];norm_num)
  rw [Complex.log_one,sub_zero,Real.log_one] at h2
  rw [value,Complex.ofReal_one,one_mul,sq_sub_sq,mul_assoc]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (sum_bound hr hc) h2 (by positivity) (by norm_num)).trans (by norm_num)

theorem sweep_le (m : ℕ) (s : ℝ) (ht : 0 ≤ t) (hr : r ∈ Icc (0:ℝ) 1) :
    |sweep m s t r 1| ≤ m*56 := by
  have hc (k : ℕ) : ‖Primitive.center m k s t‖ ≤ 1 := by
    rw [BoundaryLog.center,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact BoundaryLog.radius m ht
  rw [sweep]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => value_le (hc k) hr)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def row (m : ℕ) (F : ℝ → ℝ) (u t s : ℝ) := sweep m (s+u) t (rad m (F s)) 1

theorem row_meas (hf : Measurable F) (m : ℕ) (u t : ℝ) : Measurable (row m F u t) := by
  unfold row sweep
  apply Finset.measurable_sum
  intro k _
  have hc : Measurable (fun s => Primitive.center m k (s+u) t) := by
    simp_rw [BoundaryLog.center]
    exact measurable_const.mul (polarUnit_continuous.measurable.comp
      (show Measurable (fun s => Orbit.angle m k (s+u)) by unfold Orbit.angle;fun_prop))
  have hr : Measurable (fun s => ((rad m (F s)):ℂ)) := by
    unfold Primitive.rad
    fun_prop
  unfold value
  exact Complex.measurable_re.comp (((hr.pow_const _).sub
    (measurable_const.mul (hc.pow_const _))).mul (hr.sub hc).clog)

theorem row_int (hf : Bridge.Frame P F y) (m : ℕ) (u : ℝ) (ht : 0 ≤ t) :
    Integrable (row m F u t) phaseMeasure := by
  refine (integrable_const ((m:ℝ)*56)).mono' (row_meas hf.meas m u t).aestronglyMeasurable ?_
  filter_upwards [regular_ae 0] with s hs
  rw [Real.norm_eq_abs]
  exact sweep_le m _ ht ⟨(Real.exp_pos _).le,
    (le_abs_self _).trans (BoundaryLog.radius m (hf.cap s hs.1).1)⟩

end
end VortexM2.PanelTrace
