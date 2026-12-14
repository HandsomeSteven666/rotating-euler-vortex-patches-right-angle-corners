import VortexM2.BandAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Vertical quotient for the difference of the reflected logarithms.
See Huang, Tong and Zheng, arXiv:2608.13134v2, §2.3. On the increasing
branch of the derivative numerator a direct product inequality suffices,
so no limit at infinity is needed. -/
open Set MeasureTheory
namespace VortexM2.Reflected
noncomputable section

def D (b x : ℝ) := Real.cosh x - b
def logD (b x : ℝ) := Real.log (D b x)
def R (b x : ℝ) := Real.sinh x / D b x
def delta (b x y : ℝ) := logD b (x+y) - logD b (x-y)
def col (b a x : ℝ) := ∫ y in (0:ℝ)..a, delta b x y
def ds (b a x : ℝ) := logD b (x+a) + logD b (x-a) - 2*logD b x
def discr (b a x : ℝ) := b*Real.cosh x + b^2 - Real.cosh a - 1

variable {b a x : ℝ}

theorem pos (hb : b < 1) (x : ℝ) : 0 < D b x :=
  sub_pos.mpr (hb.trans_le (Real.one_le_cosh _))

theorem lg (hb : b < 1) (x : ℝ) : HasDerivAt (logD b) (R b x) x :=
  ((Real.hasDerivAt_cosh x).sub_const b).log (pos hb x).ne'

theorem continuous_lg (hb : b < 1) : Continuous (logD b) :=
  continuous_iff_continuousAt.mpr fun x => (lg hb x).continuousAt

theorem continuous_delta (hb : b < 1) (x : ℝ) : Continuous (delta b x) :=
  ((continuous_lg hb).comp (continuous_const.add continuous_id)).sub
    ((continuous_lg hb).comp (continuous_const.sub continuous_id))

theorem dcol (hb : b < 1) (a x : ℝ) : HasDerivAt (col b a) (ds b a x) x := by
  let J (t : ℝ) := ∫ s in (0:ℝ)..t, logD b s
  have hc := continuous_lg hb
  have hj (t : ℝ) : HasDerivAt J (logD b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp (u v : ℝ) : (∫ s in u..v, logD b s) = J v - J u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable u v)
    unfold J
    linarith
  have he : col b a = fun t => J (t+a) + J (t-a) - 2*J t := by
    funext t
    have h1 : Continuous (fun y => logD b (t+y)) := hc.comp (continuous_const.add continuous_id)
    have h2 : Continuous (fun y => logD b (t-y)) := hc.comp (continuous_const.sub continuous_id)
    unfold col delta
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
      add_zero,sub_zero,hp,hp]
    ring
  rw [he]
  convert (((hj (x+a)).comp x ((hasDerivAt_id' x).add_const a)).add
    ((hj (x-a)).comp x ((hasDerivAt_id' x).sub_const a))).sub ((hj x).const_mul (2:ℝ)) using 1
  unfold ds
  ring

theorem second (hb : b < 1) (a x : ℝ) :
    HasDerivAt (ds b a) (R b (x+a)+R b (x-a)-2*R b x) x := by
  convert (((lg hb (x+a)).comp x ((hasDerivAt_id' x).add_const a)).add
    ((lg hb (x-a)).comp x ((hasDerivAt_id' x).sub_const a))).sub
      ((lg hb x).const_mul (2:ℝ)) using 1
  ring

theorem prod (a b x : ℝ) :
    D b (x+a)*D b (x-a) - D b x ^ 2 =
      (Real.cosh a - 1)*(Real.cosh a + 1 - 2*b*Real.cosh x) := by
  unfold D
  rw [Real.cosh_add,Real.cosh_sub]
  linear_combination (Real.cosh a ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq x +
    Real.sinh x ^ 2 * Real.cosh_sq_sub_sinh_sq a

theorem fact (hb : b < 1) (a x : ℝ) :
    R b (x+a)+R b (x-a)-2*R b x =
      2*(Real.cosh a - 1)*Real.sinh x * discr b a x /
        (D b (x+a)*D b (x-a)*D b x) := by
  have ha := pos hb (x+a)
  have hm := pos hb (x-a)
  have hx := pos hb x
  unfold R
  field_simp
  have h : D b (x+a)*D b (x-a) = D b x ^ 2 +
      (Real.cosh a - 1)*(Real.cosh a+1-2*b*Real.cosh x) := by linarith [prod a b x]
  have h1 : Real.sinh (x+a)*D b (x-a) + Real.sinh (x-a)*D b (x+a) =
      2*Real.sinh x*(Real.cosh x-b*Real.cosh a) := by
    unfold D
    rw [Real.cosh_add,Real.cosh_sub,Real.sinh_add,Real.sinh_sub]
    linear_combination 2*Real.sinh x*Real.cosh x * Real.cosh_sq_sub_sinh_sq a
  unfold discr
  unfold D at h h1 ⊢
  linear_combination (Real.cosh x-b)*h1 - 2*Real.sinh x*h

theorem col_pos (hb : b < 1) (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ col b a x := by
  apply intervalIntegral.integral_nonneg ha
  intro y hy
  apply sub_nonneg.mpr
  apply Real.log_le_log (pos hb _)
  unfold D
  rw [Real.cosh_add,Real.cosh_sub]
  linarith [mul_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.sinh_nonneg_iff.mpr hy.1)]

end
end VortexM2.Reflected
