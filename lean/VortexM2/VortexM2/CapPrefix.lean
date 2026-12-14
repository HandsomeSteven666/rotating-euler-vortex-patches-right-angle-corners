import VortexM2.CapOrigin

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
def P (m : ℕ) (M y : ℝ) := weight m y * B (height m M) M y
def Total (m : ℕ) := (∫ y in (0:ℝ)..capFor m, P m (capFor m) y) < 0

theorem cap_int (e : Total m) (hx : x ∈ Ioc 0 (capFor m)) :
    IntervalIntegrable (P m (capFor m)) volume 0 x ∧
    IntervalIntegrable (P m (capFor m)) volume x (capFor m) := by
  have hi : IntervalIntegrable (P m (capFor m)) volume 0 (capFor m) := by
    by_contra hn
    exact e.ne (intervalIntegral.integral_undef hn)
  constructor
  · apply hi.mono_set
    rw [uIcc_of_le hx.1.le,uIcc_of_le (hx.1.le.trans hx.2)]
    exact Icc_subset_Icc_right hx.2
  apply hi.mono_set
  rw [uIcc_of_le hx.2,uIcc_of_le (hx.1.le.trans hx.2)]
  exact Icc_subset_Icc_left hx.1.le

/-- The endpoint M may be singular. Only open-interval comparisons enter
the estimates and strict negativity of the total entails integrability. -/
theorem partial_sum (hm : 9 ≤ m) (e : Total m) (hx : x ∈ Ioc 0 (capFor m)) :
    (∫ y in (0:ℝ)..x, P m (capFor m) y) < 0 := by
  rcases hx.2.eq_or_lt with hh|hh
  · rw [hh]; exact e
  let M := capFor m
  let A := height m M
  obtain ⟨hi,hj⟩ := cap_int e hx
  have hc := convex (by linarith [large_A hm] : 0 ≤ height m (capFor m)) M
  have h0 : (0:ℝ) ∈ Ico 0 M := ⟨le_rfl,hx.1.trans hh⟩
  have x' : x ∈ Ico 0 M := ⟨hx.1.le,hh⟩
  have hb : B A M 0 < 0 := neg_origin (caps hm).1 (large_A hm)
  rcases lt_or_ge (B A M x) 0 with h|h
  · let q := max (B A M 0) (B A M x)
    have hq : q < 0 := max_lt hb h
    have hn : (∫ y in (0:ℝ)..x, P m M y) ≤
        ∫ _ in (0:ℝ)..x, weight m x * q := by
      apply intervalIntegral.integral_mono_on hx.1.le hi (continuous_const.intervalIntegrable _ _)
      intro y hy
      have hb' : B A M y ≤ q := hc.le_on_segment h0 x' (by rwa [segment_eq_Icc hx.1.le])
      exact (mul_le_mul_of_nonneg_left hb' (Vertical.wpos m y).le).trans
        (mul_le_mul_of_nonpos_right (Vertical.wanti (by omega : 1 ≤ m) hy.2) hq.le)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hn
    exact hn.trans_lt (mul_neg_of_pos_of_neg hx.1 (mul_neg_of_pos_of_neg (Vertical.wpos _ _) hq))
  have hmono := hc.strict_mono_of_lt h0 hx.1 (hb.trans_le h)
  have hn : (∫ _ in x..M, (0:ℝ)) ≤ ∫ y in x..M, P m M y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hh.le
      (continuous_const.intervalIntegrable _ _) hj
    intro y hy
    have hu := hmono ⟨x',mem_Ici.mpr le_rfl⟩ ⟨⟨(hx.1.trans hy.1).le,hy.2⟩,hy.1.le⟩ hy.1
    exact mul_nonneg (Vertical.wpos _ _).le (h.trans hu.le)
  rw [intervalIntegral.integral_zero] at hn
  have he := intervalIntegral.integral_add_adjacent_intervals hi hj
  exact (le_add_of_nonneg_right hn).trans_lt (he.trans_lt e)
#print axioms partial_sum

end
end VortexM2.Barrier
