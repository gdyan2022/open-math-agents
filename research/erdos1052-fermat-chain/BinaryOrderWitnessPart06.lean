import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime18 : FermatBinaryOrderCheck.primeBlock 18=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime19 : FermatBinaryOrderCheck.primeBlock 19=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime20 : FermatBinaryOrderCheck.primeBlock 20=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut18 : FermatBinaryOrderCheck.cutBlock 18=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover18 : FermatRemainingPeriods.coverBlock 18=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover19 : FermatRemainingPeriods.coverBlock 19=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover20 : FermatRemainingPeriods.coverBlock 20=true := by decide +kernel

end FermatBinaryOrderEvidence
