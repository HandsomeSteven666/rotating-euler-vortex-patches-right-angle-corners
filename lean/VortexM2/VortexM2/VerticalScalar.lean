import VortexM2.VerticalDebit

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

def first (m : ℕ) (t y : ℝ) := (2*q m t)*(weight m y*y)
def last (m : ℕ) (t y : ℝ) := (q m t*t-1)*weight m y
def mid (m : ℕ) (t y : ℝ) := last m t y + K m t (t-y)
def rest (m : ℕ) (t y : ℝ) := (1-q m t*t)*weight m y / rate m

theorem fc (m : ℕ) (t : ℝ) : Continuous (first m t) :=
  continuous_const.mul ((weight_cont m).mul continuous_id')
theorem ec (m : ℕ) (t : ℝ) : Continuous (last m t) :=
  continuous_const.mul (weight_cont m)
theorem mc (m : ℕ) (t : ℝ) : Continuous (mid m t) :=
  (ec m t).add ((Kc m t).comp (continuous_const.sub continuous_id))

theorem first_total (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (hx : 0 < x) :
    (∫ y in (0:ℝ)..x, first m t y) = 2*q m t*rectPotential (rate m) x := by
  unfold first
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hx.le]
  exact congrArg (fun u => 2*q m t*u) (rect_total hm hx.le)

theorem first_pos (hm : 1 ≤ m) (ht : 0 < t) (hx : 0 < x) :
    0 < ∫ y in (0:ℝ)..x, first m t y := by
  rw [first_total m hm t hx]
  exact mul_pos (mul_pos two_pos (qp hm ht)) (rect_pos hm hx)

theorem rest_pos (hm : 1 ≤ m) (ht : 0 < t) (x : ℝ) : 0 < rest m t x :=
  div_pos (mul_pos (sub_pos.mpr (qt hm ht)) (wpos _ _)) (rate_pos hm)

theorem last_total (hm : 1 ≤ m) (t x y : ℝ) :
    (∫ z in x..y, last m t z) = rest m t y - rest m t x := by
  unfold last
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => dh hm v) ((weight_cont m).intervalIntegrable _ _)]
  unfold height rest rate
  ring

theorem K_total (hm : 1 ≤ m) (t : ℝ) :
    (∫ y in (t/2)..t, K m t (t-y)) =
      q m t / rate m * ((weight m (-(t/2))+weight m (t/2)-2) / rate m) := by
  rw [intervalIntegral.integral_comp_sub_left (K m t) t,sub_self,show t-t/2 = t/2 by ring]
  have hn : Continuous (fun x => weight m (-x)) := (weight_cont m).comp continuous_neg
  unfold K
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hn.intervalIntegrable _ _) ((weight_cont m).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => dh hm v) ((weight_cont m).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => dh hm v)
      ((weight_cont m).intervalIntegrable _ _)]
  unfold height rate
  rw [show weight m 0 = 1 by simp [weight]]
  ring

theorem mid_total (hm : 1 ≤ m) (ht : 0 < t) :
    (∫ y in (0:ℝ)..(t/2), first m t y) + (∫ y in (t/2)..t, mid m t y) = rest m t t := by
  have hk : Continuous (fun y => K m t (t-y)) := (Kc m t).comp (continuous_const.sub continuous_id)
  unfold mid
  rw [first_total m hm t (half_pos ht),intervalIntegral.integral_add
    ((ec m t).intervalIntegrable _ _) (hk.intervalIntegrable _ _),last_total hm,K_total hm]
  have hh := wshift hm ht (t/2)
  rw [show t/2-t=-(t/2) by ring] at hh
  have hb : 0 < rate m := rate_pos hm
  rw [rectPotential,show Real.exp (-(rate m)*(t/2)) = weight m (t/2) from rfl]
  unfold rest
  field_simp
  rw [neg_div]
  linear_combination 2*rate m ^ 4 * hh

theorem mid_anti (hm : 1 ≤ m) (ht : 0 < t) : Antitone (mid m t) := by
  have h (x : ℝ) : mid m t x = q m t*t*weight m x +
      q m t / rate m * (weight m x - weight m (t-x)) := by
    rw [mid,last,Kform hm ht]
    ring
  intro a b hab
  rw [h,h]
  have hw := wanti hm hab
  exact add_le_add (mul_le_mul_of_nonneg_left hw (mul_pos (qp hm ht) ht).le)
    (mul_le_mul_of_nonneg_left (sub_le_sub hw (wanti hm (sub_le_sub_left hab t)))
      (div_pos (qp hm ht) (rate_pos hm)).le)

theorem mid_pos (hm : 1 ≤ m) (ht : 0 < t) (hx : x ∈ Icc (t/2) t) :
    0 < (∫ y in (0:ℝ)..(t/2), first m t y) + (∫ y in (t/2)..x, mid m t y) := by
  rcases le_total 0 (mid m t x) with hp|hp
  · exact add_pos_of_pos_of_nonneg (first_pos hm ht (half_pos ht))
      (intervalIntegral.integral_nonneg hx.1 (fun _ hy => hp.trans (mid_anti hm ht hy.2)))
  have hn : (∫ y in x..t, mid m t y) ≤ 0 :=
    by
      rw [← neg_nonneg,← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hx.2 (fun _ hy => neg_nonneg.mpr
        ((mid_anti hm ht hy.1).trans hp))
  have h := mid_total hm ht
  rw [← intervalIntegral.integral_add_adjacent_intervals ((mc m t).intervalIntegrable _ x)
    ((mc m t).intervalIntegrable _ _)] at h
  linarith only [hn,h,rest_pos hm ht t]
#print axioms mid_pos

end
end VortexM2.Vertical
