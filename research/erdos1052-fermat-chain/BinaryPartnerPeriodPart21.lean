import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block168 : block 168=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block169 : block 169=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block170 : block 170=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block171 : block 171=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block172 : block 172=true := by decide +kernel

theorem part21 {i:ℕ} (lower:168 ≤ i) (upper:i < 173) : block i=true := by
  interval_cases i
  · exact block168
  · exact block169
  · exact block170
  · exact block171
  · exact block172

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part21
