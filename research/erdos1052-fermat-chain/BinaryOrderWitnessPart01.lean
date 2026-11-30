import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime03 : FermatBinaryOrderCheck.primeBlock 3=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime04 : FermatBinaryOrderCheck.primeBlock 4=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime05 : FermatBinaryOrderCheck.primeBlock 5=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut03 : FermatBinaryOrderCheck.cutBlock 3=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut04 : FermatBinaryOrderCheck.cutBlock 4=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut05 : FermatBinaryOrderCheck.cutBlock 5=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover03 : FermatRemainingPeriods.coverBlock 3=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover04 : FermatRemainingPeriods.coverBlock 4=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover05 : FermatRemainingPeriods.coverBlock 5=true := by decide +kernel

end FermatBinaryOrderEvidence
