import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime00 : FermatBinaryOrderCheck.primeBlock 0=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime01 : FermatBinaryOrderCheck.primeBlock 1=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime02 : FermatBinaryOrderCheck.primeBlock 2=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut00 : FermatBinaryOrderCheck.cutBlock 0=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut01 : FermatBinaryOrderCheck.cutBlock 1=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut02 : FermatBinaryOrderCheck.cutBlock 2=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover00 : FermatRemainingPeriods.coverBlock 0=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover01 : FermatRemainingPeriods.coverBlock 1=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover02 : FermatRemainingPeriods.coverBlock 2=true := by decide +kernel

end FermatBinaryOrderEvidence
