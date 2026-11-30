import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block80 : block 80=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block81 : block 81=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block82 : block 82=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block83 : block 83=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block84 : block 84=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block85 : block 85=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block86 : block 86=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block87 : block 87=true := by decide +kernel

theorem part10 {i:ℕ} (lower:80 ≤ i) (upper:i < 88) : block i=true := by
  interval_cases i
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part10
