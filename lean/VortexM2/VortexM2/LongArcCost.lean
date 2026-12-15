import VortexM2.LongArcLine

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

def baseCoeff (w u v : ℝ) :=
  1996/1000*w*(Real.pi*u-v*(Real.pi^2/3))

def tailCoeff (w u v : ℝ) :=
  195/100*w*(u*(234/100)-v*(207/100))-29/100

theorem price_base (w u v d : ℝ) :
    Integrable (base w u v d) phaseMeasure ∧
    (∫ s, base w u v d s ∂phaseMeasure) = baseCoeff w u v*d := by
  have hi : IntervalIntegrable (fun _ => u) volume 0 Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hj := Arc.mean_A.1.const_mul v
  have h : IntervalIntegrable (base w u v d) volume 0 Real.pi := (hi.sub hj).const_mul _
  refine ⟨h.1,?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold base baseCoeff
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,Arc.mean_A.2,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem average :
    IntervalIntegrable (fun s => 1-s/(2*Real.pi)) volume (3/10) Real.pi ∧
    (∫ s in (3/10)..Real.pi, 1-s/(2*Real.pi)) ≤ 207/100 := by
  have i : IntervalIntegrable (fun _ => (1:ℝ)) volume (3/10) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have j : IntervalIntegrable (fun x : ℝ => x/(2*Real.pi)) volume (3/10) Real.pi :=
    (continuous_id'.div_const _).intervalIntegrable _ _
  refine ⟨i.sub j,?_⟩
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_div,integral_id,sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [Real.pi_gt_d2,mul_le_mul_of_nonneg_left Real.pi_lt_d4.le Real.pi_pos.le]

theorem price_tail (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : d ∈ Domain) :
    IntervalIntegrable (tail w u v d) volume (3/10) Real.pi ∧
    tailCoeff w u v*d ≤ ∫ s in (3/10)..Real.pi, tail w u v d s := by
  have hp := hd.1
  have ha : (0:ℝ) < 3/10 := by norm_num
  obtain ⟨i,j,hj⟩ := Tip.powers ha Real.pi_pos
  have k := average.1
  have l := ((i.const_mul u).sub (k.const_mul v)).const_mul (195/100*d*w)
  have a := j.const_mul (75/10*d^2)
  have b : IntervalIntegrable (fun _ => 129/100*d^2) volume (3/10) Real.pi :=
    continuous_const.intervalIntegrable _ _
  refine ⟨l.sub (a.add b),?_⟩
  unfold tail tailCoeff
  rw [intervalIntegral.integral_sub l (a.add b),intervalIntegral.integral_add a b,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (i.const_mul u) (k.const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos ha Real.pi_pos,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right Arc.log_outer (by positivity : 0 ≤ u*d*w),
    mul_le_mul_of_nonneg_right average.2 (by positivity : 0 ≤ v*d*w),
    mul_le_mul_of_nonneg_right hj (sq_nonneg d),
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg d),
    mul_le_mul_of_nonneg_right hd.2 hp.le,hp]

end
end VortexM2.LongArc
