import VortexM2.ArcDiagonal
import VortexM2.MotionCenter

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

open FiniteCert

/-- The diagonal is only tested outside the proved interval. The
residual still needs its full positive-angle estimate. -/
structure Exterior (m : ℕ) (c : List ℚ) (a Y : ℝ) : Prop where
  lower : ∀ d ∈ Ioc (1/10000) Real.pi, a ≤ |diag m (graph c 0) d|
  residual : ∀ d ∈ Ioc 0 Real.pi, |traceF m (graph c 0) d| ≤ Y

theorem Exterior.full {Y : ℝ} (e : Exterior m c a Y)
    (h : ∀ d ∈ Inner, a ≤ |diag m (graph c 0) d|) : Motion.Center m c a Y := by
  refine ⟨?_,e.residual⟩
  intro d hd
  rcases le_or_gt d (1/10000) with hl|hu
  · exact h d ⟨hd.1,hl⟩
  exact e.lower d ⟨hu,hd.2⟩

abbrev test3 := Exterior 3 c3 (88/1000) (24/100000000000)
abbrev test4 := Exterior 4 c4 (114/1000) (5/10000000000)

theorem center3 (e : test3) : Motion.fixed3 :=
  e.full (fun _ hd => lower3 hd)

theorem center4 (e : test4) : Motion.fixed4 :=
  e.full (fun _ hd => lower4 hd)

structure Inputs3 : Prop where
  center : test3
  rows : Quadrature M3.mesh_ok (T3 (Motion.three_estimates (center3 center)))

structure Inputs4 : Prop where
  center : test4
  rows : Quadrature M4.mesh_ok (T4 (Motion.four_estimates (center4 center)))

theorem Inputs3.full (e : Inputs3) : Motion.Inputs3 := ⟨center3 e.center,e.rows⟩
theorem Inputs4.full (e : Inputs4) : Motion.Inputs4 := ⟨center4 e.center,e.rows⟩

theorem three (h : Inputs3) : ∃! x : E, Certified 3 c3 x := Motion.three h.full
theorem four (h : Inputs4) : ∃! x : E, Certified 4 c4 x := Motion.four h.full

#print axioms three
#print axioms four

end
end VortexM2.Arc
