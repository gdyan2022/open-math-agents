import BinaryChildSieveSets08
import FermatOrdinaryCountMass
import FermatOrdinaryCutRestrict
import FermatOrdinaryCutSuccessor
import FermatOrdinaryPrefixClip

/-! The possible successors of exact ordinary-prime prefixes at period 8039. -/
namespace FermatRank64Midwindow
open FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem e11736 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤62) (st:State n [131071,155383,262147,524287,4194271,12347911,16777183,33554167,116917561,197566591,395133181,1073733343,1073758207,2079620083,3161065447,3741361951,5213778052177,6473861562367] 3000000000000000) : False := by
  obtain ⟨p,pm,stp⟩:=FermatOrdinaryCutSuccessor.next (K:=24) (R:=37) (N:=1914238712356111770449084073247138856560311436682003493325242098960564224) (d:=957119356178057516934884776104130856616296862499506843431343406255645909) (lo:=3000000000000001) (hi:=7625465932528874)
    h bad st few (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel)
  have cut:=FermatOrdinaryPrefixClip.clipped (A:=595589187300) (R:=37) (N:=1914238712356111770449084073247138856560311436682003493325242098960564224) (d:=957119356178057516934884776104130856616296862499506843431343406255645909) (K:=4503668346847231) (V:=3648014400436030441211999533405082354589405086839615614585326565002870171411168637188063342941379188935819278859704802409319393585405210335733814001841908328540236957155)
    h bad few st stp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [21703249192581876,24278840185216356,27761662245155440,32733532805300148,40409037854800355,53816988911763366,83206609326705879,199301990381752183] (by decide +kernel)
  have reduced:=FermatOrdinaryCutRestrict.shorter (cap:=4503668346847230) h stp (by decide +kernel) (by omega) pm
  have inc:∀q∈FermatOrdinaryCutSuccessor.possible [131071,155383,262147,524287,4194271,12347911,16777183,33554167,116917561,197566591,395133181,1073733343,1073758207,2079620083,3161065447,3741361951,5213778052177,6473861562367] 3000000000000001 4503668346847230,q∈([]:List ℕ):=by decide +kernel
  have fewp:=inc p reduced
  exact List.not_mem_nil fewp
def row6310:List ℕ:=[131071,155383,262147,524287,4194271,12347911,16777183,33554167,116917561,197566591,395133181,1073733343,1073758207,2079620083,3161065447,3741361951,5213778052177,6473861562367]
theorem same6310:row6310.toFinset=FermatWindowSuccessorSieve.s325:=by decide +kernel
theorem close6310 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤62)
    (st:State n row6310 3000000000000000):False:=e11736 h bad few st
end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.e11736
