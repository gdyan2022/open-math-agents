import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block136 : block 136=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block137 : block 137=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block138 : block 138=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block139 : block 139=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block140 : block 140=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block141 : block 141=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block142 : block 142=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block143 : block 143=true := by decide +kernel

theorem part17 {i:ℕ} (lower:136 ≤ i) (upper:i < 144) : block i=true := by
  interval_cases i
  · exact block136
  · exact block137
  · exact block138
  · exact block139
  · exact block140
  · exact block141
  · exact block142
  · exact block143

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part17
