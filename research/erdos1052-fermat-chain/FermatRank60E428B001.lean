import FermatNextOrdinaryMass
import FermatRank60E428B000

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem case428_24 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤58) (st:State n [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70368206127103,828652498124287] 3000000000000000) : False := by
  obtain ⟨p,pm,s⟩:=FermatNextOrdinaryState.next (R:=35) (N:=25989389262867964151025000518906040310955269414668999432664907491348838012258212217614237696) (d:=12994694631433995406602802416591213539712966252441766047222641410733076875807280587699304637) (hi:=34116812788117950)
    h bad st few (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have covered:∀ q∈options 3000000000000001 34116812788117950 [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70368206127103,828652498124287],q∈([4503668346847231,4503805788946447,5338919226834943,9007474134745087,10340245660762111,19516279137247231,26517343723323391]:List ℕ):=by decide +kernel
  have chosen:=covered p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
  rcases chosen with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case428_12 h bad few s
  · exact case428_18 h bad few s
  · exact case428_19 h bad few s
  · exact case428_20 h bad few s
  · exact case428_21 h bad few s
  · exact case428_22 h bad few s
  · exact case428_23 h bad few s
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.case428_24
