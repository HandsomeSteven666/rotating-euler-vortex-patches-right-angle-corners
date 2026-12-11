import VortexM2.ShortLeaves

namespace VortexM2
open QPoly

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf0_checked :
    leafChecks (shortRestricted (0) (1/4)) 12 (67669/100000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf1_checked :
    leafChecks (shortRestricted (1/4) (3/8)) 12 (32467/25000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf2_checked :
    leafChecks (shortRestricted (3/8) (7/16)) 12 (38293/25000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf3_checked :
    leafChecks (shortRestricted (7/16) (1/2)) 12 (167059/100000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf4_checked :
    leafChecks (shortRestricted (1/2) (9/16)) 12 (173069/100000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf5_checked :
    leafChecks (shortRestricted (9/16) (5/8)) 12 (43561/25000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf6_checked :
    leafChecks (shortRestricted (5/8) (3/4)) 12 (3483/2000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf7_checked :
    leafChecks (shortRestricted (3/4) (7/8)) 12 (84033/50000000000000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf8_checked :
    leafChecks (shortRestricted (7/8) (15/16)) 12 (327/195312500000) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shortLeaf9_checked :
    leafChecks (shortRestricted (15/16) (1)) 12 (2361/1000000000000) = true := by
  decide +kernel


end VortexM2
#print axioms VortexM2.shortLeaf0_checked
#print axioms VortexM2.shortLeaf1_checked
#print axioms VortexM2.shortLeaf2_checked
#print axioms VortexM2.shortLeaf3_checked
#print axioms VortexM2.shortLeaf4_checked
#print axioms VortexM2.shortLeaf5_checked
#print axioms VortexM2.shortLeaf6_checked
#print axioms VortexM2.shortLeaf7_checked
#print axioms VortexM2.shortLeaf8_checked
#print axioms VortexM2.shortLeaf9_checked
