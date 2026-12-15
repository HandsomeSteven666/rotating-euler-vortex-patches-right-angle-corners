import VortexM2.MomentsArea

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

abbrev unit : ℝ := 2/10^16

structure Test (F : ℝ → ℝ) : Prop where
  int : IntervalIntegrable F volume Tail.cut Real.pi
  price : ∀ a h, Panel a h → |(∫ s in a..a+h, F s) - value F a h| ≤ unit

theorem test_area (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) : Test (area m G) := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cp.2]
    apply (Tail.base_i m hg.meas hg.cap cp).1.congr
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have hp := pc.trans hs.1
    have he : Real.cos s < 1 := lt_of_le_of_ne (Real.cos_le_one _)
      (fun e => hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith only [hp,Real.pi_pos] : -(2*Real.pi) < s)
        (by linarith only [hs.2,Real.pi_pos] : s < 2*Real.pi)).mp e))
    exact Primitive.flux_col (by omega : 1 ≤ m) he _
  intro a h p
  refine (price p (area_cell ht hg hm p)).trans ?_
  exact (mul_le_mul_of_nonneg_right p.short (by norm_num [error] : 0 ≤ error 10000)).trans
    (by norm_num [error,unit])

theorem test_edge (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) : Test (edge m G) := by
  refine ⟨Tail.edge_i m hg.meas hg.cap cp,?_⟩
  intro a h p
  refine (price p (edge_cell ht hg hm p)).trans ?_
  have hp := p.center.1
  have he : 10*h ≤ mid a h := by rw [mid]; linarith only [p.width,p.step]
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp,unit]
  linarith only [he,p.step]

theorem Test.sub (ht : Test F) (ha : Tail.cut ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable F volume a b := by
  apply ht.int.mono_set
  rw [uIcc_of_le hab,uIcc_of_le cp.2]
  exact Icc_subset_Icc ha hb

end
end VortexM2.Moments
