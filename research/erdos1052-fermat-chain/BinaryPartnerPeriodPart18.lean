import BinaryPartnerPeriodTable

namespace FermatGlobalPeriodTable

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block144 : block 144=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block145 : block 145=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block146 : block 146=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block147 : block 147=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block148 : block 148=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block149 : block 149=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block150 : block 150=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem block151 : block 151=true := by decide +kernel

theorem part18 {i:ℕ} (lower:144 ≤ i) (upper:i < 152) : block i=true := by
  interval_cases i
  · exact block144
  · exact block145
  · exact block146
  · exact block147
  · exact block148
  · exact block149
  · exact block150
  · exact block151

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.part18
