import VortexM2.ArchDiscount

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

abbrev edge : ℝ := 7/2
abbrev main := B factor roof

theorem r_pos : 0 < roof := by norm_num [roof]

theorem r_big : edge < roof := by norm_num [edge,roof]

theorem base_int (hx : x ∈ Icc 0 roof) : IntervalIntegrable baseline volume 0 x := by
  apply Arch.total.1.mono_set
  rw [uIcc_of_le hx.1,uIcc_of_le r_pos.le]
  exact Icc_subset_Icc_right hx.2

theorem base_origin : main 0 < 0 :=
  neg_origin (by norm_num [roof]) (by linarith [height_bounds.1])

theorem initial (hx : x ∈ Icc 0 edge) :
    (∫ y in (0:ℝ)..x, baseline y) ≤ 0 ∧ (1 ≤ x → (∫ y in (0:ℝ)..x, baseline y) ≤ -1) := by
  have he := hx.2.trans_lt r_big
  have hi := base_int ⟨hx.1,he.le⟩
  have hc := Barrier.convex (by linarith [height_bounds.1] : 0 ≤ factor) roof
  have h0 : (0:ℝ) ∈ Ico 0 roof := ⟨le_rfl,r_pos⟩
  have hx' : x ∈ Ico 0 roof := ⟨hx.1,he⟩
  rcases le_or_gt (main x) 0 with h|h
  · have hn {a : ℝ} (ha : a ∈ Icc 0 x) : (∫ y in a..x, baseline y) ≤ 0 := by
      rw [← neg_nonneg,← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg ha.2
      intro y hy
      have hs : y ∈ segment ℝ 0 x := by
        rw [segment_eq_Icc hx.1]
        exact ⟨ha.1.trans hy.1,hy.2⟩
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonneg_of_nonpos (Vertical.wpos 8 y).le
        ((hc.le_on_segment h0 hx' hs).trans (max_le base_origin.le h))
    refine ⟨hn (left_mem_Icc.mpr hx.1),?_⟩
    intro huv
    have hj := Panels.before 8 (by norm_num [roof] : 1 < roof) he
    have i := Panels.before 8 r_pos (by norm_num [roof] : 1 < roof)
    have hu := hn ⟨zero_le_one,huv⟩
    have hh := Arch.one
    unfold baseline at hu hh ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals i hj]
    linarith only [hu,hh]
  have hp : 0 < x := lt_of_le_of_ne hx.1 (by
    intro h'
    rw [← h'] at h
    exact base_origin.not_le h.le)
  have hm := hc.strict_mono_of_lt h0 hp (base_origin.trans h)
  have hj := Panels.before 8 he r_big
  have hu : 0 ≤ ∫ y in x..edge, baseline y := by
    apply intervalIntegral.integral_nonneg hx.2
    intro y hy
    have hl := hm.monotoneOn ⟨hx',mem_Ici.mpr le_rfl⟩ ⟨⟨hx.1.trans hy.1,hy.2.trans_lt r_big⟩,hy.1⟩ hy.1
    exact mul_nonneg (Vertical.wpos 8 y).le (h.le.trans hl)
  have hh : (∫ y in (0:ℝ)..edge, baseline y) ≤ -1 := seven
  unfold baseline at hi hu hh ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj] at hh
  constructor
  · linarith only [hu,hh]
  intro _
  linarith only [hu,hh]

end
end VortexM2.Arch
