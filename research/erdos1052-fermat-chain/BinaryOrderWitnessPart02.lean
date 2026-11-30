import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime06 : FermatBinaryOrderCheck.primeBlock 6=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime07 : FermatBinaryOrderCheck.primeBlock 7=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime08 : FermatBinaryOrderCheck.primeBlock 8=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut06 : FermatBinaryOrderCheck.cutBlock 6=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut07 : FermatBinaryOrderCheck.cutBlock 7=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut08 : FermatBinaryOrderCheck.cutBlock 8=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover06 : FermatRemainingPeriods.coverBlock 6=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover07 : FermatRemainingPeriods.coverBlock 7=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover08 : FermatRemainingPeriods.coverBlock 8=true := by decide +kernel

end FermatBinaryOrderEvidence
