import VortexM2.OrchidTiles
import VortexM2.OrchidMatch

namespace VortexM2.Orchid
open Graded (edge place)
open Frond (position)
open Sap (knot)
open Calyx (arg Chart gap log96 l96)

set_option maxHeartbeats 3000000

theorem match10 : Match tile10 6 6 6 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile10,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match11 : Match tile11 6 7 6 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile11,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match12 : Match tile12 7 7 6 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile12,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match13 : Match tile13 7 7 7 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile13,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match14 : Match tile14 7 8 7 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile14,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match15 : Match tile15 7 8 8 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile15,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match16 : Match tile16 8 8 8 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile16,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match17 : Match tile17 8 9 8 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile17,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match18 : Match tile18 8 9 9 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile18,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

theorem match19 : Match tile19 9 9 9 := by
  have hl := log96
  norm_num [l96] at hl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    norm_num [offset,gap,place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width,edge,
      position,Sap.span,knot,Chart.time,arg,tile19,abs_le] <;>
    (try constructor) <;> linarith only [hl.1,hl.2]

end VortexM2.Orchid
