import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime12 : FermatBinaryOrderCheck.primeBlock 12=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime13 : FermatBinaryOrderCheck.primeBlock 13=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime14 : FermatBinaryOrderCheck.primeBlock 14=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut12 : FermatBinaryOrderCheck.cutBlock 12=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut13 : FermatBinaryOrderCheck.cutBlock 13=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut14 : FermatBinaryOrderCheck.cutBlock 14=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover12 : FermatRemainingPeriods.coverBlock 12=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover13 : FermatRemainingPeriods.coverBlock 13=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover14 : FermatRemainingPeriods.coverBlock 14=true := by decide +kernel

end FermatBinaryOrderEvidence
