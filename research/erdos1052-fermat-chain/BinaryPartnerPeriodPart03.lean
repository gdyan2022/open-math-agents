import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block24 : block 24=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block25 : block 25=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block26 : block 26=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block27 : block 27=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block28 : block 28=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block29 : block 29=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block30 : block 30=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block31 : block 31=true := by decide +kernel

theorem part03 {i:ℕ} (lower:24 ≤ i) (upper:i < 32) : block i=true := by
  interval_cases i
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part03
