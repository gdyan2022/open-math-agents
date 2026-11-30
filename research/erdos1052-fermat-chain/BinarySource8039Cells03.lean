import BinarySource8039Data

/-! Bounded ordinary-prime data at partner 1543489 and cutoff ten to the eighteenth. -/
namespace FermatSource8039Window
open FermatOrdinaryPool
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell12 : block 12=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell13 : block 13=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell14 : block 14=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell15 : block 15=true := by decide +kernel
end FermatSource8039Window
