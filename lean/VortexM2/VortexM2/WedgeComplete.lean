import VortexM2.WedgeUpper
import VortexM2.Stage4

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

theorem slopes (hm : 9 ≤ m) : Barrier.Slopes m small big := by
  have hs : small ≤ big := ss.trans (by norm_num [big])
  have hM : small*Real.pi^2 ≤ capFor m :=
    (mul_le_mul_of_nonneg_right ss (sq_nonneg _)).trans
      (le_trans (by nlinarith [pi4,Real.pi_pos] : 1/40*Real.pi^2 ≤ 4) (Barrier.caps hm).1)
  have w := Barrier.cone sp hs hM
  have hf (G : ℝ → ℝ) (hg : G ∈ strip (Barrier.lower small) (Barrier.upper big (capFor m))) :=
    flux_bounds (by omega : 1 ≤ m) (Monotone.measurable hg.2)
      (fun _ h h' => (interior_height w hg ⟨h,h'⟩).1)
      (fun s h => (w.cap hg s h).2.1)
  refine ⟨sp,hs,hM,?_,?_⟩
  · intro G hg d hd h
    have hc : Cap G (capFor m) K := by
      intro s hx
      obtain ⟨hl,hu,hk⟩ := w.cap hg s hx
      have hK : big*(2*Real.pi) ≤ K := by unfold big K; linarith [pi4]
      exact ⟨hl,hu,hk.trans (mul_le_mul_of_nonneg_right hK hx.1.le)⟩
    have h' : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hd.1).le,by linarith [hd.2,hd.1]⟩
    have hh : small*Barrier.curve d/2 ≤ G (d/2) := by
      refine le_trans ?_ (hg.1.1 _)
      rw [Barrier.eval _ h',mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ sp.le
      unfold Barrier.curve
      nlinarith [sq_nonneg d]
    exact low hm hd rfl hg.2 hc hh h (hf G hg).1.le
  intro G hg d hd hb h
  have hu : 1000000*d ≤ big*Barrier.curve d := by
    unfold big
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (Barrier.base ⟨hd.1.le,hd.2⟩).1
    nlinarith [Real.pi_gt_three,hd.1]
  exact high hm hd hu ⟨by linarith [hd.1],hb.le⟩ hg.2 (w.cap hg) h (hf G hg).2

theorem all_slopes : ParabolicEstimates :=
  fun _ hm => ⟨small,big,slopes hm⟩

/-- No external numerical, transversality or existence hypotheses. -/
theorem strict_ge_nine (m : ℕ) (hm : 9 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  Barrier.existence hm (slopes hm)

#check strict_ge_nine
#print axioms all_slopes
#print axioms strict_ge_nine

end
end VortexM2.Wedge
