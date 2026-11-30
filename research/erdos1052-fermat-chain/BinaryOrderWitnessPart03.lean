import BinaryOrderWitnessData

namespace FermatBinaryOrderEvidence

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime09 : FermatBinaryOrderCheck.primeBlock 9=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime10 : FermatBinaryOrderCheck.primeBlock 10=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prime11 : FermatBinaryOrderCheck.primeBlock 11=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut09 : FermatBinaryOrderCheck.cutBlock 9=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut10 : FermatBinaryOrderCheck.cutBlock 10=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cut11 : FermatBinaryOrderCheck.cutBlock 11=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover09 : FermatRemainingPeriods.coverBlock 9=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover10 : FermatRemainingPeriods.coverBlock 10=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem cover11 : FermatRemainingPeriods.coverBlock 11=true := by decide +kernel

end FermatBinaryOrderEvidence
