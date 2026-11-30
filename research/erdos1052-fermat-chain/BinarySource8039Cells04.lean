import BinarySource8039Data

/-! Bounded ordinary-prime data at partner 1543489 and cutoff ten to the eighteenth. -/
namespace FermatSource8039Window
open FermatOrdinaryPool
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell16 : block 16=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell17 : block 17=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell18 : block 18=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell19 : block 19=true := by decide +kernel
end FermatSource8039Window
