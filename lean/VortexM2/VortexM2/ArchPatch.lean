import VortexM2.ArchSpeed

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem realize (hm : 2 ≤ m) (e : Cone L U M κ)
    (linear : ∃ c > 0, ∀ d ∈ Ioc 0 Real.pi, c*d ≤ L d) (hg : G ∈ strip L U)
    (hs : Solves m G) (hq : 1/4 < speed m G) :
    CertifiedMfoldRightAnglePatch m (extendPhase G) (speed m (extendPhase G)) := by
  have hm1 : 1 ≤ m := by omega
  have h := Vertical.trans hm1 hg.2 (e.cap hg)
    (fun _ hx => (interior_height e hg hx).1) hq
  obtain ⟨c,hc,hl⟩ := linear
  have hu : Cap G M (max 1 κ) := by
    intro s hx
    obtain ⟨ha,hb,hu⟩ := e.cap hg s hx
    exact ⟨ha,hb,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1.le)⟩
  have hc' := Corner.signs hm (le_max_left 1 κ) hc (Monotone.measurable hg.2) hu
    (fun s hx => (hl s hx).trans (hg.1.1 s))
  have g := profile hm1 e hg hs h hc'
  refine Sector.strict hm g ?_ ?_
  · intro d hd
    rw [H_ext,extend_eq G ⟨hd.1.le,hd.2⟩,hs d hd]
  · intro d hd
    have hgt := interior_height e hg hd
    have hd' := height_deriv (m := m) hm1 ⟨hd.1.le,hd.2⟩ hgt.1
      (Monotone.measurable hg.2) (e.cap hg)
    rw [H_ext,extend_eq G ⟨hd.1.le,hd.2⟩,hd'.deriv,hs d hd,mul_zero,sub_zero,neg_ne_zero]
    exact (h d hd _ ⟨hgt.1,hg.2 hd.2⟩ (at_cut hg.2 d) (hs d hd)).ne'

/-- The top comparison is sufficient for the eighth order, with a separate speed estimate. -/
theorem eight_of_test (hc : Test 8 roof) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 8 G Ω ∧ 1/4 < Ω := by
  have hM : roof ∈ Ioc 1 6 := by norm_num [roof]
  obtain ⟨G,hg,hs⟩ := Arch.solve (by decide) hM (by norm_num [roof]) hc
  have e := cone (M := roof) ⟨hM.1.le,hM.2⟩
  have hq := fast (by decide) e hg hs margin
  refine ⟨_,_,Arch.realize (by decide) e ⟨small*Real.pi,mul_pos sp Real.pi_pos,
    fun _ hd => Barrier.linear sp hd⟩ hg hs hq,?_⟩
  rw [speed,Band.flux_eq]
  exact hq

#print axioms eight_of_test

end
end VortexM2.Arch
