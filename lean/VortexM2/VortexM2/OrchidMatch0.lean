import VortexM2.OrchidTiles
import VortexM2.OrchidMatch

namespace VortexM2.Orchid
open Graded (edge place)
open Frond (position)
open Sap (knot)
open Calyx (arg Chart gap log96 l96)

set_option maxHeartbeats 3000000

theorem match0 : Match tile0 3 5 0 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile0,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match1 : Match tile1 3 5 1 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile1,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match2 : Match tile2 4 5 1 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile2,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match3 : Match tile3 4 5 2 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile3,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match4 : Match tile4 4 5 3 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile4,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match5 : Match tile5 5 5 3 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile5,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match6 : Match tile6 5 5 4 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile6,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match7 : Match tile7 5 6 4 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile7,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match8 : Match tile8 5 6 5 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile8,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match9 : Match tile9 6 6 5 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile9,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

end VortexM2.Orchid
