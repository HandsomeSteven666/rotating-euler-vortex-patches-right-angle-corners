import VortexM2.ProbeTail

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem start (flag : Bool) : price flag 0 < 0 := by
  have h : vertex flag ⟨0,-1⟩ = true := by cases flag <;> decide +kernel
  have he := (vertex_ok h).2
  norm_num at he
  exact he.trans_lt (by norm_num)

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

theorem between {flag : Bool} (ha : 0 ≤ a) (hx : x ∈ Icc a roof)
    (hl : cost flag a ≤ z) (hr : cost flag roof ≤ z) : cost flag x ≤ z := by
  rcases hx.2.eq_or_lt with he|he
  · exact he.symm ▸ hr
  have hp := ha.trans hx.1
  have hc := convex flag
  have h0 : (0:ℝ) ∈ Ico 0 roof := ⟨le_rfl,roof_pos⟩
  have hu : x ∈ Ico 0 roof := ⟨hp,he⟩
  obtain ⟨i,j⟩ := parts (full flag).1 ⟨hp,hx.2⟩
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
  have hn : (∫ _ in x..roof, (0:ℝ)) ≤ ∫ y in x..roof, value flag y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo he.le
      (continuous_const.intervalIntegrable _ _) j
    intro y hy
    have hh := hm ⟨hu,mem_Ici.mpr le_rfl⟩ ⟨⟨hp.trans hy.1.le,hy.2⟩,hy.1.le⟩ hy.1
    exact mul_nonneg (Vertical.wpos _ _).le (h.trans hh).le
  rw [intervalIntegral.integral_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals i j] at hr
  exact (le_add_of_nonneg_right hn).trans hr

theorem nonpos (flag : Bool) (hx : x ∈ Icc 0 roof) : cost flag x ≤ 0 :=
  between le_rfl hx (by simp [cost]) ((full flag).2.trans (by split <;> norm_num))

theorem enough (hx : x ∈ Icc level roof) : cost false x ≤ -6/5 :=
  between level_pos.le hx early (full false).2

#print axioms enough
#print axioms nonpos

end
end VortexM2.Probe
