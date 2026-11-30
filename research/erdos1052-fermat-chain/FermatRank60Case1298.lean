import FermatRank60E1298B004
import FermatRank60Sets05

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row1298 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,2079620083,2147483647,16636960663,17180131327,25288523647,34360786951,6473861562367,70368206127103,281474439839743]
theorem row1298_eq : row1298.toFinset = lab420 := by decide +kernel
theorem close1298 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row1298 3000000000000000) : False := case1298_102 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close1298
