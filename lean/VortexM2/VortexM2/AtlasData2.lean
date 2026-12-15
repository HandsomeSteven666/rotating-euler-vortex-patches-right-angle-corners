import VortexM2.AtlasEngine

namespace VortexM2.Atlas

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test2 : test Density.a2 = true := by decide +kernel

end VortexM2.Atlas
