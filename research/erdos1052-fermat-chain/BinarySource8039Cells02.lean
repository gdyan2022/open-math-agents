import BinarySource8039Data

/-! Bounded ordinary-prime data at partner 1543489 and cutoff ten to the eighteenth. -/
namespace FermatSource8039Window
open FermatOrdinaryPool
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell8 : block 8=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell9 : block 9=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell10 : block 10=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell11 : block 11=true := by decide +kernel
end FermatSource8039Window
