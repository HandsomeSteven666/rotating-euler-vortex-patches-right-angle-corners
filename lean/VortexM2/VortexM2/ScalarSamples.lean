import VortexM2.ScalarHats
import VortexM2.M2SliceClosure

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

abbrev Rows := PhaseInterval → ℝ → ℝ
def Valid (R : Rows) := ∀ x, Integrable (R x) phaseMeasure
def samples (g : HatMesh) (R : Rows) (f : WeightedBanach) : Vec :=
  fun i => pair (R (g.point i)) f

def proxy (G : Grid d w) (i : Idx) (s : ℝ) :=
  ∑ j : Idx, C d i j * hats G j s

theorem proxy_int (G : Grid d w) (i : Idx) : Integrable (proxy G i) phaseMeasure :=
  integrable_finset_sum _ fun j _ => (hats_int G j).const_mul _

theorem proxy_pair (G : Grid d w) (i : Idx) (f : WeightedBanach) :
    pair (proxy G i) f = mv (C d) (avg G f) i := by
  unfold proxy mv
  rw [pair_sum (K := fun j s => C d i j * hats G j s) (fun j => (hats_int G j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => by rw [pair_const,hats_eq]

/-- Real signed moments of the density against the nodal basis. -/
def entry (g : HatMesh) (R : Rows) (i j : Idx) :=
  ∫ s, R (g.point i) s * g.spline (Slice.unitVec j) (hatCoord s) ∂phaseMeasure

theorem entry_eq (g : HatMesh) (R : Rows) (i j : Idx) :
    samples g R (g.J (Slice.unitVec j)) i = entry g R i j := by
  unfold samples pair entry
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Real.pi)
    measurableSet_Ioc] with s hs
  rw [show clampPhase s = ⟨s,hs.1.le,hs.2⟩ from clampPhase_at_interval ⟨s,hs.1.le,hs.2⟩]
  rfl

structure NodeTests (G : Grid d w) (R : Rows) : Prop where
  moments : ∀ i, (∑ j, |entry G.mesh R i j - C d i j|) ≤ rad d i
  mass : ∀ i, (∫ s, |R (G.mesh.point i) s - proxy G i s| ∂phaseMeasure) ≤ delta d i

variable {G : Grid d w} {R : Rows}

theorem NodeTests.density (h : NodeTests G R) (hr : Valid R) (f : WeightedBanach) :
    Encloses d (samples G.mesh R f) (avg G f) (delta d) ‖f‖ := by
  intro i
  rw [← proxy_pair]
  exact pair_error (hr _) (proxy_int G i) (h.mass i) f

theorem NodeTests.entries (h : NodeTests G R) (i : Idx) :
    (∑ j, |samples G.mesh R (G.mesh.J (Slice.unitVec j)) i - C d i j|) ≤ rad d i := by
  simp_rw [entry_eq]
  exact h.moments i

end
end VortexM2.Scalar
