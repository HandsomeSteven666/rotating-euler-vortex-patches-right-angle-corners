import VortexM2.SpanLower
import VortexM2.AxisFrontIntegral

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def extra (d : ℝ) := (Ioc 0 d).indicator (fun _ => 2*d)
def front (d s : ℝ) := 9/20*s + 2*(s*peak d s) + 12/5*d + extra d s

theorem extra_bounds (hd : 0 < d) (hs : 0 < s) :
    0 ≤ extra d s ∧ 4*(s*(Real.log (max s d)-Real.log s)) ≤ extra d s := by
  unfold extra
  rcases le_or_gt s d with h|h
  · rw [indicator_of_mem (show s ∈ Ioc 0 d from ⟨hs,h⟩)]
    exact ⟨by positivity,by linarith only [origin hd hs]⟩
  rw [indicator_of_not_mem (show s ∉ Ioc 0 d from fun e => h.not_le e.2),max_eq_left h.le]
  simp

theorem front_le (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) :
    s * |weight m y * K m d t s y| ≤ front d s := by
  have hp := g.angle.1
  have he := extra_bounds h.arg.1 hp
  have hr := refund hm h g hx hy
  rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (weight_le m g.pos))
    hp.le).trans ?_
  rw [← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp,K,front]
  constructor
  · linarith only [mul_nonneg hp.le (peak_pos h.arg.1 hs hx),hr.2,he.2,
      mul_le_mul_of_nonneg_left (tighter h g hs hx hy) hp.le]
  unfold peak
  linarith only [hx,hr.1,he.1,mul_le_mul_of_nonneg_left (upper (close h g hs hx hy)) hp.le]

theorem front_price (hd : 0 < d) : IntervalIntegrable (front d) volume 0 (2*d) ∧
    (∫ s in (0:ℝ)..2*d, front d s) = 117/10*d^2 := by
  have ha : IntervalIntegrable (fun s => (9:ℝ)/20*s) volume 0 (2*d) :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hb := (linear_peak d).1.const_mul (2:ℝ)
  have hc : IntervalIntegrable (fun _ : ℝ => 12/5*d) volume 0 (2*d) :=
    continuous_const.intervalIntegrable _ _
  have hp : 0 ≤ 2*d := by positivity
  have hr := inter_eq_left.mpr (Ioc_subset_Ioc (le_refl (0:ℝ)) (show d ≤ 2*d by linarith))
  have hi : IntervalIntegrable (extra d) volume 0 (2*d) := by
    rw [extra,intervalIntegrable_iff_integrableOn_Ioc_of_le hp,IntegrableOn,
      integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,hr]
    exact (continuous_const.intervalIntegrable _ d).1
  have he : (∫ s in (0:ℝ)..2*d, extra d s) = 2*d^2 := by
    rw [extra,intervalIntegral.integral_of_le hp,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,hr,← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  refine ⟨((ha.add hb).add hc).add hi,?_⟩
  unfold front
  rw [intervalIntegral.integral_add ((ha.add hb).add hc) hi,he,
    intervalIntegral.integral_add (ha.add hb) hc,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    (linear_peak d).2,intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

end
end VortexM2.Span
