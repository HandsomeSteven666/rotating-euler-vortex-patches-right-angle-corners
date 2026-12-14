import VortexM2.NodeData

namespace VortexM2.Nodes
open TracePanel

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem endpoint_ok : valid tables endSamples ends = true := by decide +kernel

theorem panel0 : valid tables p0 (panels.getD 0 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel1 : valid tables p1 (panels.getD 1 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel2 : valid tables p2 (panels.getD 2 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel3 : valid tables p3 (panels.getD 3 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel4 : valid tables p4 (panels.getD 4 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel5 : valid tables p5 (panels.getD 5 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel6 : valid tables p6 (panels.getD 6 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel7 : valid tables p7 (panels.getD 7 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel8 : valid tables p8 (panels.getD 8 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel9 : valid tables p9 (panels.getD 9 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel10 : valid tables p10 (panels.getD 10 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel11 : valid tables p11 (panels.getD 11 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel12 : valid tables p12 (panels.getD 12 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel13 : valid tables p13 (panels.getD 13 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel14 : valid tables p14 (panels.getD 14 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel15 : valid tables p15 (panels.getD 15 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel16 : valid tables p16 (panels.getD 16 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel17 : valid tables p17 (panels.getD 17 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel18 : valid tables p18 (panels.getD 18 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel19 : valid tables p19 (panels.getD 19 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel20 : valid tables p20 (panels.getD 20 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel21 : valid tables p21 (panels.getD 21 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel22 : valid tables p22 (panels.getD 22 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel23 : valid tables p23 (panels.getD 23 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel24 : valid tables p24 (panels.getD 24 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel25 : valid tables p25 (panels.getD 25 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel26 : valid tables p26 (panels.getD 26 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel27 : valid tables p27 (panels.getD 27 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel28 : valid tables p28 (panels.getD 28 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel29 : valid tables p29 (panels.getD 29 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel30 : valid tables p30 (panels.getD 30 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel31 : valid tables p31 (panels.getD 31 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel32 : valid tables p32 (panels.getD 32 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel33 : valid tables p33 (panels.getD 33 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

theorem panel34 : valid tables p34 (panels.getD 34 ⟨0,0,0,[]⟩).coeffs = true := by
  decide +kernel

private theorem glue {s : Samples} {ss : List Samples} {p : Panel} {ps : List Panel}
    (h : valid tables s p.coeffs = true) (hs : checkPanels tables ss ps = true) :
    checkPanels tables (s::ss) (p::ps) = true := by rw [checkPanels,h,hs]; rfl

theorem regular_ok : checkPanels tables regular panels = true := by
  unfold regular panels
  refine glue panel0 ?_
  refine glue panel1 ?_
  refine glue panel2 ?_
  refine glue panel3 ?_
  refine glue panel4 ?_
  refine glue panel5 ?_
  refine glue panel6 ?_
  refine glue panel7 ?_
  refine glue panel8 ?_
  refine glue panel9 ?_
  refine glue panel10 ?_
  refine glue panel11 ?_
  refine glue panel12 ?_
  refine glue panel13 ?_
  refine glue panel14 ?_
  refine glue panel15 ?_
  refine glue panel16 ?_
  refine glue panel17 ?_
  refine glue panel18 ?_
  refine glue panel19 ?_
  refine glue panel20 ?_
  refine glue panel21 ?_
  refine glue panel22 ?_
  refine glue panel23 ?_
  refine glue panel24 ?_
  refine glue panel25 ?_
  refine glue panel26 ?_
  refine glue panel27 ?_
  refine glue panel28 ?_
  refine glue panel29 ?_
  refine glue panel30 ?_
  refine glue panel31 ?_
  refine glue panel32 ?_
  refine glue panel33 ?_
  refine glue panel34 ?_
  rfl

#print axioms regular_ok
#print axioms endpoint_ok
end VortexM2.Nodes
