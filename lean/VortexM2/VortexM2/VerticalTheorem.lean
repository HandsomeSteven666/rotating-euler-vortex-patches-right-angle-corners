import VortexM2.VerticalSecond
import VortexM2.TopSpeed

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

/-- A vertical root on the completed monotone graph is simple. No inverse,
continuity or strict monotonicity of the given graph is required. -/
theorem trans (hm : 1 ≤ m) (hg : Monotone G) (hc : Cap G M κ)
    (hp : ∀ s ∈ Ioc 0 Real.pi, 0 < G s) (hs : 1/4 < speed m G) : Trans m G := by
  intro d hd t ht h hz
  rcases le_total d (Real.pi/2) with hf|hf
  · exact tip hm hd h hf ⟨ht.1,ht.2.trans (hc _ ⟨Real.pi_pos,le_rfl⟩).2.1⟩ hg hc hs hz
  exact far_half hm hd h hf ht.1 hg hc hp hz

structure Walls (m : ℕ) (L U : ℝ → ℝ) (M κ : ℝ) : Prop where
  cone : Cone L U M κ
  contact : Band.Contact m L U
  linear : ∃ c > 0, ∀ d ∈ Ioc 0 Real.pi, c*d ≤ L d

theorem Walls.inputs {L U : ℝ → ℝ} (e : Walls m L U M κ) (hm : 1 ≤ m) :
    Band.Inputs m L U M κ :=
  ⟨e.cone,e.contact,e.linear,fun _ hg _ _ hs => trans hm hg.2 (e.cone.cap hg)
    (fun _ hd => (interior_height e.cone hg hd).1) hs⟩

theorem existence {L U : ℝ → ℝ} (hm : 5 ≤ m)
    (e : Walls m L U (capFor m) κ) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  obtain ⟨G,hg,hs⟩ := strong hm (e.inputs (by omega))
  exact ⟨G,_,hg,hs⟩

#print axioms trans
#print axioms existence

end
end VortexM2.Vertical
