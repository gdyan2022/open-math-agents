import BinarySource8039Data

/-! Bounded ordinary-prime data at partner 1543489 and cutoff ten to the eighteenth. -/
namespace FermatSource8039Window
open FermatOrdinaryPool
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell32 : block 32=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell33 : block 33=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell34 : block 34=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cell35 : block 35=true := by decide +kernel
end FermatSource8039Window
