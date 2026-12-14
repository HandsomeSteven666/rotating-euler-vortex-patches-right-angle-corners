import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

open Set
namespace VortexM2
noncomputable section

def radius : ℝ := 1 / 200000000
/-- Rounded bounds for the 128-node prefix-32 envelope. -/
def contractionCap : ℝ := 19 / 20
def preconditionerCap : ℝ := 944
def residualCap : ℝ := 24 / 100000000000000

theorem m2_relaxed_selfmap_slack :
    radius - (preconditionerCap * residualCap + contractionCap * radius) =
      2344 / 100000000000000 := by
  norm_num [preconditionerCap, residualCap, contractionCap, radius]

theorem scalar_ball_margin :
    preconditionerCap * residualCap + contractionCap * radius < radius := by
  norm_num [preconditionerCap, residualCap, contractionCap, radius]

theorem existsUnique_closedBall_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → X) (c : X) (r δ q : ℝ)
    (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hδ : dist (f c) c ≤ δ)
    (hLip : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      dist (f x) (f y) ≤ q * dist x y)
    (hBall : δ + q * r ≤ r) :
    ∃! x, x ∈ Metric.closedBall c r ∧ f x = x := by
  let s := Metric.closedBall c r
  have hc : c ∈ s := by simpa [s, Metric.mem_closedBall] using hr
  have hm : MapsTo f s s := by
    intro x hx
    have hxr : dist x c ≤ r := hx
    change dist (f x) c ≤ r
    calc
      dist (f x) c ≤ dist (f x) (f c) + dist (f c) c := dist_triangle _ _ _
      _ ≤ q * dist x c + δ := add_le_add (hLip x hx c hc) hδ
      _ ≤ r := by linarith [mul_le_mul_of_nonneg_left hxr hq0]
  let k : NNReal := ⟨q, hq0⟩
  have hcon : ContractingWith k (hm.restrict f s s) := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hLip x.1 x.2 y.1 y.2
  obtain ⟨x, hx, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm hcon hc
      (edist_ne_top c (f c))
  refine ⟨x, ⟨hx, hfix⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have hL := hLip y hy x hx
  rw [hfy, hfix] at hL
  by_cases he : y = x
  · exact he
  · have hp : 0 < dist y x := dist_pos.mpr he
    have hstrict : q * dist y x < 1 * dist y x :=
      mul_lt_mul_of_pos_right hq1 hp
    rw [one_mul] at hstrict
    exact False.elim ((not_lt_of_ge hL) hstrict)

theorem m2_caps_imply_closedBall_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → X) (c : X)
    (hδ : dist (f c) c ≤ preconditionerCap * residualCap)
    (hLip : ∀ x ∈ Metric.closedBall c radius, ∀ y ∈ Metric.closedBall c radius,
      dist (f x) (f y) ≤ contractionCap * dist x y) :
    ∃! x, x ∈ Metric.closedBall c radius ∧ f x = x :=
  existsUnique_closedBall_fixedPoint f c radius (preconditionerCap * residualCap)
    contractionCap (by norm_num [radius]) (by norm_num [contractionCap])
    (by norm_num [contractionCap]) hδ hLip scalar_ball_margin.le
end
end VortexM2
#print axioms VortexM2.scalar_ball_margin
#print axioms VortexM2.existsUnique_closedBall_fixedPoint
#print axioms VortexM2.m2_caps_imply_closedBall_fixedPoint
