import VortexM2.SixTail

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}


theorem start_le (flag : Bool) : price flag 0 ≤ -7/10 := by
  have h : vertex flag ⟨0,-7/10⟩ = true := by cases flag <;> decide +kernel
  have he := (vertex_ok h).2
  norm_num at he ⊢
  exact he

theorem start (flag : Bool) : price flag 0 < 0 :=
  (start_le flag).trans_lt (by norm_num)

theorem plate (flag : Bool) :
    price flag level ≤ if flag then 0 else -7/10 := by
  have h : vertex flag ⟨3/2,if flag then 0 else -7/10⟩ = true := by cases flag <;> decide +kernel
  have he := (vertex_ok h).2
  cases flag <;> norm_num [level,Probe.level] at he ⊢ <;> exact he

theorem below (flag : Bool) (hy : y ∈ Icc 0 level) :
    price flag y ≤ if flag then 0 else -7/10 := by
  have hs : y ∈ segment ℝ 0 level := by rw [segment_eq_Icc level_pos.le]; exact hy
  exact ((convex flag).le_on_segment ⟨le_rfl,roof_pos⟩ ⟨level_pos.le,gap⟩ hs).trans
    (max_le ((start_le flag).trans (by split <;> norm_num)) (plate flag))

theorem parts {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 roof) (hx : x ∈ Icc 0 roof) :
    IntervalIntegrable f volume 0 x ∧ IntervalIntegrable f volume x roof := by
  constructor
  · apply hi.mono_set
    rw [uIcc_of_le hx.1,uIcc_of_le roof_pos.le]
    exact Icc_subset_Icc_right hx.2
  apply hi.mono_set
  rw [uIcc_of_le hx.2,uIcc_of_le roof_pos.le]
  exact Icc_subset_Icc_left hx.1

def cost (flag : Bool) (x : ℝ) := ∫ y in (0:ℝ)..x, value flag y

theorem between {flag : Bool} (ha : 0 ≤ a) (hb : b ≤ roof) (hx : x ∈ Icc a b)
    (hl : cost flag a ≤ z) (hr : cost flag b ≤ z) : cost flag x ≤ z := by
  rcases hx.2.eq_or_lt with he|he
  · exact he.symm ▸ hr
  have he := he.trans_le hb
  have hp := ha.trans hx.1
  have hc := convex flag
  have h0 : (0:ℝ) ∈ Ico 0 roof := ⟨le_rfl,roof_pos⟩
  have hu : x ∈ Ico 0 roof := ⟨hp,he⟩
  have i := inside flag roof_pos he
  have j : IntervalIntegrable (value flag) volume x b := by
    apply (full flag).1.mono_set
    rw [uIcc_of_le hx.2,uIcc_of_le roof_pos.le]
    exact Icc_subset_Icc hp hb
  unfold cost at hl hr ⊢
  rcases le_or_gt (price flag x) 0 with h|h
  · have hn : (∫ y in a..x, value flag y) ≤ 0 := by
      rw [← neg_nonneg,← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hx.1
      intro y hy
      have hs : y ∈ segment ℝ 0 x := by
        rw [segment_eq_Icc hp]
        exact ⟨ha.trans hy.1,hy.2⟩
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Vertical.wpos _ _).le
        ((hc.le_on_segment h0 hu hs).trans (max_le (start flag).le h)))
    have ha' := hx.1.trans_lt he
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (inside flag roof_pos ha') (inside flag ha' he)]
    exact (add_le_of_nonpos_right hn).trans hl
  have hpx := lt_of_le_of_ne hp (by
    intro hh
    rw [← hh] at h
    exact (start flag).not_le h.le)
  have hm := hc.strict_mono_of_lt h0 hpx ((start flag).trans h)
  have hn : (∫ _ in x..b, (0:ℝ)) ≤ ∫ y in x..b, value flag y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hx.2
      (continuous_const.intervalIntegrable _ _) j
    intro y hy
    have hh := hm ⟨hu,mem_Ici.mpr le_rfl⟩ ⟨⟨hp.trans hy.1.le,hy.2.trans_le hb⟩,hy.1.le⟩ hy.1
    exact mul_nonneg (Vertical.wpos _ _).le (h.trans hh).le
  rw [intervalIntegral.integral_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals i j] at hr
  exact (le_add_of_nonneg_right hn).trans hr


theorem short_A (hx : x ∈ Icc level seam) : cost true x ≤ -3/10 :=
  between level_pos.le zones.2.le hx halfA middleA

theorem short_B (hx : x ∈ Icc level seam) : cost false x ≤ -1 :=
  between level_pos.le zones.2.le hx early middle

theorem long_A (hx : x ∈ Icc level roof) : cost true x ≤ 65/100 :=
  between level_pos.le le_rfl hx (halfA.trans (by norm_num)) (full true).2

end
end VortexM2.Six
