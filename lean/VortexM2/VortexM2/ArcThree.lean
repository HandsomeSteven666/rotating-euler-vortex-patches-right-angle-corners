import VortexM2.ArcPower

namespace VortexM2.Arc
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem tail3 : tailTest Low.a3 = true := by decide +kernel
theorem geom3 : geom Low.a3 = true := by decide +kernel
theorem slope3 : slopeTest Low.a3 = true := by decide +kernel

#print axioms tail3
#print axioms geom3
#print axioms slope3
end VortexM2.Arc
