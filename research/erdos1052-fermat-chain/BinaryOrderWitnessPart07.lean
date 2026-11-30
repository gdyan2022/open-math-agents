import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime21 : FermatBinaryOrderCheck.primeBlock 21=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime22 : FermatBinaryOrderCheck.primeBlock 22=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime23 : FermatBinaryOrderCheck.primeBlock 23=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover21 : FermatRemainingPeriods.coverBlock 21=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover22 : FermatRemainingPeriods.coverBlock 22=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover23 : FermatRemainingPeriods.coverBlock 23=true := by decide +kernel

end FermatBinaryOrderEvidence
