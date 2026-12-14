import VortexM2.VerticalRate

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

def logV (d s v : ℝ) := logs d v s
def P (d s v : ℝ) := pair d v s
def reg (d s : ℝ) := Real.cos (s-d) < 1 ∧ Real.cos (s+d) < 1

theorem dl (h : reg d s) (v : ℝ) : HasDerivAt (logV d s) (P d s v) v :=
  (Reflected.lg h.1 v).add (Reflected.lg h.2 v)

theorem cl (h : reg d s) : Continuous (logV d s) :=
  continuous_iff_continuousAt.mpr fun v => (dl h v).continuousAt

theorem cp (h : reg d s) : Continuous (P d s) :=
  (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const)
    (kernelN_ne_of_cos_lt h.1)).add
    (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const)
      (kernelN_ne_of_cos_lt h.2))

theorem pn (d s : ℝ) (hx : 0 ≤ x) : 0 ≤ P d s x := by
  rcases hx.eq_or_lt with e|e
  · subst x; simp [P,pair,Reflected.mass]
  exact pair_nn _ _ e

theorem lm (h : reg d s) : MonotoneOn (logV d s) (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (cl h).continuousOn
    (fun x _ => (dl h x).hasDerivWithinAt)
    (fun _ hx => pn _ _ (interior_subset hx))

def weighted (m : ℕ) (d s x : ℝ) := weight m x * logV d s x
def avg (m : ℕ) (d s t x : ℝ) :=
  q m t * (∫ v in (x-t)..x, weighted m d s v) - weight m x * logV d s (x-t)
def gain (m : ℕ) (d s t x : ℝ) :=
  weight m x * (q m t * (logV d s x - logV d s (t-x)) + P d s (t-x))
def debit (m : ℕ) (d s t x : ℝ) := K m t (t-x) * P d s (t-x)

theorem gw (m : ℕ) (h : reg d s) : Continuous (weighted m d s) :=
  (weight_cont m).mul (cl h)

theorem gc (m : ℕ) (t : ℝ) (h : reg d s) : Continuous (gain m d s t) :=
  (weight_cont m).mul ((continuous_const.mul ((cl h).sub ((cl h).comp
    (continuous_const.sub continuous_id)))).add ((cp h).comp (continuous_const.sub continuous_id)))

theorem dc (m : ℕ) (t : ℝ) (h : reg d s) : Continuous (debit m d s t) :=
  ((Kc m t).mul (cp h)).comp (continuous_const.sub continuous_id)

theorem avg_nonneg (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) (hx : t ≤ x) :
    0 ≤ avg m d s t x := by
  have hi : (∫ v in x-t..x, weight m v * logV d s (x-t)) ≤
      ∫ v in x-t..x, weighted m d s v :=
    intervalIntegral.integral_mono_on (by linarith : x-t ≤ x)
      (((weight_cont m).mul continuous_const).intervalIntegrable _ _)
      ((gw m h).intervalIntegrable _ _)
      (fun v hv => mul_le_mul_of_nonneg_left
        (lm h (sub_nonneg.mpr hx) ((sub_nonneg.mpr hx).trans hv.1) hv.1) (wpos m v).le)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => dh hm v) ((weight_cont m).intervalIntegrable _ _)] at hi
  have hh := mul_le_mul_of_nonneg_left hi (qp hm ht).le
  rw [← mul_assoc,qint hm ht] at hh
  exact sub_nonneg.mpr hh

theorem avg_deriv (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) (x : ℝ) :
    HasDerivAt (avg m d s t) (gain m d s t x) x := by
  let A (x : ℝ) := ∫ v in (0:ℝ)..x, weighted m d s v
  have hc := gw m h
  have ha (u : ℝ) : HasDerivAt A (weighted m d s u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 u)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : avg m d s t = fun u => q m t*(A u-A (u-t))-weight m u*logV d s (u-t) := by
    funext u
    have he' := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (u-t)) (hc.intervalIntegrable (u-t) u)
    unfold avg A
    rw [← he',add_sub_cancel_left]
  rw [he]
  have ht' := (hasDerivAt_id' x).sub_const t
  convert (((ha x).sub ((ha (x-t)).comp x ht')).const_mul (q m t)).sub
    ((dw m x).mul ((dl h (x-t)).comp x ht')) using 1
  have hh := wshift hm ht x
  unfold rate at hh
  rw [gain,weighted,weighted,show logV d s (t-x) = logV d s (x-t) by
    rw [← neg_sub x t]; exact logs_even _ _ _,show P d s (t-x) = -P d s (x-t) by
    rw [← neg_sub x t]; exact pair_odd _ _ _]
  simp only [Function.comp_apply]
  linear_combination logV d s (x-t)*hh

end
end VortexM2.Vertical
