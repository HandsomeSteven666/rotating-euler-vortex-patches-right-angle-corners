import VortexM2.ScalarSamples

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

/-- The interpolant uses only the two actual rows adjacent to x.
The weighted space pins the row at knot zero to zero. -/
def node (g : HatMesh) (R : Rows) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | i+1 => if h : i < 128 then R (g.point ⟨i,h⟩) else fun _ => 0

variable {R : Rows}

theorem node_int (g : HatMesh) (hr : Valid R) (i : ℕ) :
    Integrable (node g R i) phaseMeasure := by
  cases i with
  | zero => exact integrable_zero _ _ _
  | succ i =>
    rw [node]
    split
    · exact hr _
    exact integrable_zero _ _ _

theorem node_eq (g : HatMesh) (R : Rows) (i : ℕ) (f : WeightedBanach) :
    pair (node g R i) f = sample (samples g R f) i := by
  cases i with
  | zero => simp [pair,node,sample]
  | succ i => by_cases hi : i < 128 <;> simp [pair,node,sample,hi,samples]

def chord (g : HatMesh) (R : Rows) (k : ℕ) (x : PhaseInterval) (s : ℝ) :=
  (1-g.ramp k (hatCoord x))*node g R k s + g.ramp k (hatCoord x)*node g R (k+1) s

theorem chord_int (g : HatMesh) (hr : Valid R) (k : ℕ) (x : PhaseInterval) :
    Integrable (chord g R k x) phaseMeasure :=
  ((node_int g hr k).const_mul _).add ((node_int g hr (k+1)).const_mul _)

theorem chord_eq (hr : Valid R) (hk : k < 128) {x : PhaseInterval}
    (hx : hatCoord x ∈ Icc (g.knot k) (g.knot (k+1))) (f : WeightedBanach) :
    pair (chord g R k x) f = (g.J (samples g R f)).1 x := by
  change pair _ _ = g.spline (samples g R f) (hatCoord x)
  unfold chord
  rw [g.affine _ hk hx,pair_add ((node_int g hr k).const_mul _)
    ((node_int g hr (k+1)).const_mul _),pair_const,pair_const,node_eq,node_eq]

structure Tests (G : Grid d w) (R : Rows) : Prop extends NodeTests G R where
  cells : ∀ k < 128, ∀ x : PhaseInterval,
    hatCoord x ∈ Icc (G.mesh.knot k) (G.mesh.knot (k+1)) →
    (∫ s, |R x s - chord G.mesh R k x s| ∂phaseMeasure) ≤ height d k

theorem Tests.local_error {G : Grid d w} (h : Tests G R) (hr : Valid R) (hk : k < 128)
    {x : PhaseInterval} (hx : hatCoord x ∈ Icc (G.mesh.knot k) (G.mesh.knot (k+1)))
    (f : WeightedBanach) :
    |pair (R x) f - (G.mesh.J (samples G.mesh R f)).1 x| ≤ height d k * ‖f‖ := by
  rw [← chord_eq hr hk hx]
  exact pair_error (hr x) (chord_int _ hr k x) (h.cells k hk x hx) f

end
end VortexM2.Scalar
