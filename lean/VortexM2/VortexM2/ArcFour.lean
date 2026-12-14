import VortexM2.ArcPower

namespace VortexM2.Arc
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem tail4 : tailTest Low.a4 = true := by decide +kernel
theorem geom4 : geom Low.a4 = true := by decide +kernel
theorem slope4 : slopeTest Low.a4 = true := by decide +kernel

#print axioms tail4
#print axioms geom4
#print axioms slope4
end VortexM2.Arc
