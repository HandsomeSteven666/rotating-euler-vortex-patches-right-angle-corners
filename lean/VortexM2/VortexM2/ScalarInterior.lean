import VortexM2.ScalarPhysical

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable {m : ℕ} {F : ℝ → ℝ} {x : PhaseInterval}

/-- Values on physical mesh knots are unique, including the pinned endpoint. -/
theorem knot_row (m : ℕ) (F : ℝ → ℝ) (hn : k ≤ 128) (hx : hatCoord x = g.knot k) :
    node g (physical m F) k = physical m F x := by
  cases k with
  | zero =>
    have he : x = zeroPhase := Subtype.ext (monotone.injOn x.2 zeroPhase.2
      (hx.trans (g.start.trans hatCoord_zero.symm)))
    rw [he,funext (physical_zero m F)]
    rfl
  | succ k =>
    rw [node,dif_pos (show k < 128 from hn)]
    have he : x = g.point ⟨k,hn⟩ :=
      Subtype.ext (monotone.injOn x.2 (g.point ⟨k,hn⟩).2 (hx.trans (g.at_point ⟨k,hn⟩).symm))
    rw [he]

theorem exact_knot (m : ℕ) (F : ℝ → ℝ) (hk : k < 128)
    (hx : hatCoord x = g.knot k ∨ hatCoord x = g.knot (k+1)) :
    chord g (physical m F) k x = physical m F x := by
  funext s
  unfold chord
  rcases hx with h|h
  · rw [g.ramp_zero hk h.le,knot_row m F hk.le h]
    ring
  rw [g.ramp_one hk h.ge,knot_row m F hk h]
  ring

structure Checks (G : Grid d w) (m : ℕ) (F : ℝ → ℝ) : Prop extends
    NodeTests G (physical m F) where
  inside : ∀ k < 128, ∀ x : PhaseInterval,
    hatCoord x ∈ Ioo (G.mesh.knot k) (G.mesh.knot (k+1)) →
    (∫ s, |physical m F x s - chord G.mesh (physical m F) k x s| ∂phaseMeasure) ≤ height d k

theorem Checks.full {G : Grid d w} (h : Checks G m F) : Tests G (physical m F) := by
  refine ⟨h.toNodeTests,?_⟩
  intro k hk x hx
  by_cases he : hatCoord x = G.mesh.knot k ∨ hatCoord x = G.mesh.knot (k+1)
  · rw [exact_knot m F hk he]
    simpa only [sub_self,abs_zero,integral_zero] using (G.height_le hk).1
  exact h.inside k hk x ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp he).1),
    lt_of_le_of_ne hx.2 (not_or.mp he).2⟩

#print axioms exact_knot

end
end VortexM2.Scalar
