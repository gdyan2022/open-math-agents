import FermatRank60E2982B000
import FermatRank60Sets05

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row2982 : List ℕ := [131071,155383,262147,524287,4194271,12347911,16777183,33554167,116917561,197566591,395133181,1073733343,1073758207,2079620083,2147483647,16636960663,17180131327,245193896886271]
theorem row2982_eq : row2982.toFinset = lab402 := by decide +kernel
theorem close2982 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row2982 3000000000000000) : False := case2982_18 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close2982
