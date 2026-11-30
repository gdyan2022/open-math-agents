import BinaryFixedPool8039Large

namespace FermatFixedPool8039Large

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem group0 : block 0=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem group1 : block 1=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem group2 : block 2=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem group3 : block 3=true := by decide +kernel

end FermatFixedPool8039Large
