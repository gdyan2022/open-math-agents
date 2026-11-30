import FermatNextOrdinaryMass
import FermatRank60E464B000

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem case464_24 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤58) (st:State n [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,828652498124287] 3000000000000000) : False := by
  obtain ⟨p,pm,s⟩:=FermatNextOrdinaryState.next (R:=35) (N:=13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384) (d:=6976580010477893691307879936399126504813844419368916882899085531607894539515584858425027470488613211) (hi:=34105991541863558)
    h bad st few (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have covered:∀ q∈options 3000000000000001 34105991541863558 [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,828652498124287],q∈([4503668346847231,4503805788946447,5338919226834943,9007474134745087,10340245660762111,19516279137247231,26517343723323391]:List ℕ):=by decide +kernel
  have chosen:=covered p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
  rcases chosen with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case464_12 h bad few s
  · exact case464_18 h bad few s
  · exact case464_19 h bad few s
  · exact case464_20 h bad few s
  · exact case464_21 h bad few s
  · exact case464_22 h bad few s
  · exact case464_23 h bad few s
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.case464_24
