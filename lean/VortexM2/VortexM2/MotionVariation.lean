import VortexM2.MotionPath

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

variable {Y C : ℝ}

theorem trace_bound (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (hY : Y ≤ 1)
    (he : |traceF m (graph c 0) d| ≤ Y) :
    |2/(m:ℝ)*d*traceF m (graph c x) d| ≤ 2/(m:ℝ)*Real.pi*Y+660*radius34 := by
  have hl : |(d:ℝ)*traceF m (graph c 0) d| ≤ Real.pi*Y := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul d.2.2 he (abs_nonneg _) Real.pi_pos.le
  have hh := path hm hc hx hd (he.trans hY)
  rw [mul_sub] at hh
  have hb := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [mul_assoc,abs_mul,abs_of_pos (rate hm).1]
  linarith only [mul_le_mul_of_nonneg_left hb (rate hm).1.le,
    mul_le_mul_of_nonneg_left hl (rate hm).1.le,mul_le_mul_of_nonneg_right (rate hm).2 rp.le]

theorem slack (hC : 330 ≤ C) :
    260*radius34*budget + 660*radius34 ≤ C*radius34*budget := by
  have hp : 0 < budget := by linarith [credit]
  linarith only [rp,mul_le_mul_of_nonneg_left credit rp.le,
    mul_le_mul_of_nonneg_right hC (mul_pos rp hp).le]

/-- The nonlinear estimate is uniform on the entire ball, including d = 0.
The only input about the residual is at the fixed center. -/
theorem variation (hm : 2 ≤ m) (hc : Small c) (hY : Y ≤ 1) (hC : 330 ≤ C)
    (he : ∀ d : PhaseInterval, |traceF m (graph c 0) d| ≤ Y)
    (x : E) (hx : x ∈ region) (v : E) (d : PhaseInterval) :
    |slopeF m (graph c x) v d - principal m c v d| ≤ loss m Y C * ‖v‖ := by
  have hy : 0 ≤ Y := (abs_nonneg _).trans (he d)
  have hr := rp
  have hb : 0 < budget := by linarith [credit]
  have hc' : 0 < C := by linarith
  have hl : 0 ≤ loss m Y C := by
    change 0 ≤ 2/(m:ℝ)*Real.pi*Y + C*radius34*budget
    positivity
  rcases d.2.1.eq_or_lt with hz|hd
  · have hh : slopeF m (graph c x) v d = principal m c v d := by
      simp [slopeF,Low.principal,row,diag,den,← hz]
    rw [hh,sub_self,abs_zero]
    exact mul_nonneg hl (norm_nonneg _)
  have hv : |v.1 d| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v.1 d
  have ht := trace_bound hm hc hx hd hY (he d)
  have hq : |2/(m:ℝ)*d*traceF m (graph c x) d*v.1 d| ≤
      (2/(m:ℝ)*Real.pi*Y+660*radius34)*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul ht hv (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [show slopeF m (graph c x) v d - principal m c v d =
        (lead m (graph c x) v d - principal m c v d) -
        (2/(m:ℝ)*d*traceF m (graph c x) d*v.1 d) by unfold slopeF lead; ring]
  apply (abs_sub _ _).trans
  change _ ≤ (2/(m:ℝ)*Real.pi*Y+C*radius34*budget)*‖v‖
  linarith only [lead_diff hm hc hx hd v,hq,mul_le_mul_of_nonneg_right (slack hC) (norm_nonneg v)]

#print axioms variation

end
end VortexM2.Motion
