import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime15 : FermatBinaryOrderCheck.primeBlock 15=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime16 : FermatBinaryOrderCheck.primeBlock 16=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime17 : FermatBinaryOrderCheck.primeBlock 17=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut15 : FermatBinaryOrderCheck.cutBlock 15=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut16 : FermatBinaryOrderCheck.cutBlock 16=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut17 : FermatBinaryOrderCheck.cutBlock 17=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover15 : FermatRemainingPeriods.coverBlock 15=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover16 : FermatRemainingPeriods.coverBlock 16=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover17 : FermatRemainingPeriods.coverBlock 17=true := by decide +kernel

end FermatBinaryOrderEvidence
