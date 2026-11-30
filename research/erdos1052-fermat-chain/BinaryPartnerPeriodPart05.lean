import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block40 : block 40=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block41 : block 41=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block42 : block 42=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block43 : block 43=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block44 : block 44=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block45 : block 45=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block46 : block 46=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block47 : block 47=true := by decide +kernel

theorem part05 {i:ℕ} (lower:40 ≤ i) (upper:i < 48) : block i=true := by
  interval_cases i
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part05
