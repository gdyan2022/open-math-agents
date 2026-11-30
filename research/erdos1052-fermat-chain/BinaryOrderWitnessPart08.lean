import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime24 : FermatBinaryOrderCheck.primeBlock 24=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime25 : FermatBinaryOrderCheck.primeBlock 25=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover24 : FermatRemainingPeriods.coverBlock 24=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover25 : FermatRemainingPeriods.coverBlock 25=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover26 : FermatRemainingPeriods.coverBlock 26=true := by decide +kernel

end FermatBinaryOrderEvidence
