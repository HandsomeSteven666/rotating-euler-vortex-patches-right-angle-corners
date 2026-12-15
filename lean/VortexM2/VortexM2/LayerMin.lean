import VortexM2.LayerKernel

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

theorem cut_anti {L U : ℝ → ℝ} (h : L ≤ U) (y : ℝ) :
    cutHeight U y ≤ cutHeight L y := by
  apply csInf_le_csInf
  · refine ⟨0,?_⟩
    rintro s (rfl|hs)
    · exact Real.pi_pos.le
    exact hs.1.1.le
  · exact ⟨_,mem_insert _ _⟩
  rintro s (rfl|hs)
  · exact mem_insert _ _
  exact mem_insert_of_mem _ (show s ∈ {x : ℝ | x ∈ Ioc 0 Real.pi ∧ y ≤ U x}
    from ⟨hs.1,hs.2.trans (h s)⟩)

theorem tail_min {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ r s : ℝ, 0 ≤ r → s ≤ Real.pi → r ≤ s → 0 ≤ f r → 0 ≤ f s)
    (ha : 0 ≤ a) (hc : c ≤ Real.pi) (hr : r ∈ Icc a c) :
    min (∫ s in a..Real.pi, f s) (∫ s in c..Real.pi, f s) ≤
      ∫ s in r..Real.pi, f s := by
  have i (x z : ℝ) := hf.intervalIntegrable (μ := volume) x z
  rcases le_or_gt 0 (f r) with hz|hz
  · have hh : 0 ≤ ∫ s in r..c, f s := intervalIntegral.integral_nonneg hr.2
      (fun s hs => h r s (ha.trans hr.1) (hs.2.trans hc) hs.1 hz)
    apply (min_le_right _ _).trans
    rw [← intervalIntegral.integral_add_adjacent_intervals (i r c) (i c Real.pi)]
    exact le_add_of_nonneg_left hh
  have hh : (∫ s in a..r, f s) ≤ 0 := by
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hr.1
    intro s hs
    exact neg_nonneg.mpr (le_of_not_ge (fun he => hz.not_le (h s r (ha.trans hs.1)
      (hr.2.trans hc) hs.2 he)))
  apply (min_le_left _ _).trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (i a r) (i r Real.pi)]
  exact add_le_of_nonpos_left hh

theorem layer_min (hg : G ∈ Cell.band m) (hb : b ∈ Icc 0 t) (hy : 0 < y) (hne : t ≠ y)
    (ha : b*Real.sinh y ≤ delta d t y) :
    min (horiz (Cell.top m) (test m d t b) y) (horiz (Cell.bot m) (test m d t b) y) ≤
    horiz G (test m d t b) y := by
  have hw := Cell.walls m
  have hf : Continuous (fun s => test m d t b (s,y)) := by
    unfold Source.test W V
    dsimp only
    exact (continuous_const.mul (kernelW_angle_continuous d t y hy hne)).sub
      (continuous_const.mul (continuous_const.mul (kernelU_angle_continuous hy)))
  exact tail_min hf (fun _ _ => single_cross hb hy hne ha)
    (layer_cut m hw.Umono t y).1.1 (layer_cut m hw.Lmono t y).1.2
    ⟨cut_anti hg.1.2 y,cut_anti hg.1.1 y⟩

end
end VortexM2.Layer
