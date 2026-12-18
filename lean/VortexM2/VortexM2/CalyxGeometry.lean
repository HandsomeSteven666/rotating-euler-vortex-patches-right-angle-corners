import VortexM2.CalyxData

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

set_option maxHeartbeats 1800000

theorem align0 : Align q0 0 0 := by
  have hl := log2
  norm_num [l2] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q0,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align1 : Align q1 0 1 := by
  have hl := log2
  norm_num [l2] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q1,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align2 : Align q2 0 2 := by
  have hl := log2
  norm_num [l2] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q2,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align3 : Align q3 1 2 := by
  have hl := log2
  norm_num [l2] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q3,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align4 : Align q4 1 3 := by
  have hl := log2
  norm_num [l2] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q4,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align5 : Align q5 2 4 := by
  have hl := log96
  norm_num [l96] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q5,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem align6 : Align q6 2 5 := by
  have hl := log96
  norm_num [l96] at hl
  constructor <;>
    norm_num [gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,q6,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

end
end VortexM2.Calyx
