import VortexM2.AtlasEngine

namespace VortexM2.Atlas

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem test3 : test Density.a3 = true := by decide +kernel

end VortexM2.Atlas
