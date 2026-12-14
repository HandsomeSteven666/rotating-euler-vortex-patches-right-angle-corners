import VortexM2.VerticalPrimitive

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

theorem debit_eq (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) :
    (∫ x in (t/2)..t, debit m d s t x) = -avg m d s t (t/2) := by
  have ha (x : ℝ) : HasDerivAt (fun v => K m t v * logV d s v)
      (q m t * (weighted m d s (-x) + weighted m d s x) + K m t x * P d s x) x := by
    convert (Kd m hm t x).mul (dl h x) using 1
    rw [weighted,weighted,show logV d s (-x) = logV d s x from logs_even _ _ _]
    ring
  have hw := gw m h
  have hn : Continuous (fun v => weighted m d s (-v)) := hw.comp continuous_neg
  have ha' := (hn.add hw).intervalIntegrable (μ := volume) 0 (t/2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ha x) ((ha'.const_mul (q m t)).add (((Kc m t).mul (cp h)).intervalIntegrable _ _))
  rw [intervalIntegral.integral_add (ha'.const_mul _) (((Kc m t).mul (cp h)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (hn.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _),Khalf hm ht,show K m t 0 = 0 by simp [K]] at he
  change (∫ x in (t/2)..t, (fun v => K m t v * P d s v) (t-x)) = _
  rw [intervalIntegral.integral_comp_sub_left (fun v => K m t v * P d s v) t,sub_self,show t-t/2=t/2 by ring,
    avg,show t/2-t=-(t/2) by ring,show logV d s (-(t/2)) = logV d s (t/2) from logs_even _ _ _]
  linarith only [he]

theorem gain_le (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) (hx : x ∈ Icc (t/2) t) :
    debit m d s t x ≤ gain m d s t x := by
  have hu := pn d s (sub_nonneg.mpr hx.2)
  have h1 := lm h (sub_nonneg.mpr hx.2) ((half_pos ht).le.trans hx.1) (by linarith [hx.1])
  exact (mul_le_mul_of_nonneg_right (Kbounds hm ht hx).2 hu).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (qp hm ht).le
      (sub_nonneg.mpr h1))) (wpos _ _).le)

theorem gain_late (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) (hx : t ≤ x) :
    0 ≤ (∫ y in (t/2)..t, gain m d s t y - debit m d s t y) +
      ∫ y in t..x, gain m d s t y := by
  have cg := gc m t h
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) ((dc m t h).intervalIntegrable _ _),
    debit_eq hm ht h,sub_add_eq_add_sub,
    intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _),intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => avg_deriv hm ht h y) (cg.intervalIntegrable _ _)]
  linarith only [avg_nonneg hm ht h hx]
#print axioms gain_late

end
end VortexM2.Vertical
