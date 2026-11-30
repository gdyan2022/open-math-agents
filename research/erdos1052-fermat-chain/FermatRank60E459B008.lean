import FermatNextOrdinaryMass
import FermatRank60E459B000
import FermatRank60E459B005
import FermatRank60E459B006
import FermatRank60E459B007

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem case459_192 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤58) (st:State n [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,828652498124287,1219767446077951] 3000000000000000) : False := by
  obtain ⟨p,pm,s⟩:=FermatNextOrdinaryState.next (R:=34) (N:=17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568) (d:=8509805181739105015702887400827345522329938023031720664374325074563780412176638007207146695456825424815386994410661) (hi:=164741256486769588)
    h bad st few (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have covered:∀ q∈options 3000000000000001 164741256486769588 [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,828652498124287,1219767446077951],q∈([4503668346847231,4503805788946447,5338919226834943,9007474134745087,10340245660762111,19516279137247231,26517343723323391,53033873918916607,102714295342925311,139557744801579007,144119586155921407,151193986714631143]:List ℕ):=by decide +kernel
  have chosen:=covered p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
  rcases chosen with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case459_0 h bad few s
  · exact case459_1 h bad few s
  · exact case459_121 h bad few s
  · exact case459_164 h bad few s
  · exact case459_184 h bad few s
  · exact case459_185 h bad few s
  · exact case459_186 h bad few s
  · exact case459_187 h bad few s
  · exact case459_188 h bad few s
  · exact case459_189 h bad few s
  · exact case459_190 h bad few s
  · exact case459_191 h bad few s
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.case459_192
