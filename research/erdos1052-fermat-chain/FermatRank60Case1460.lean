import FermatRank60E1460B002
import FermatRank60Sets05

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row1460 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,2079620083,2147483647,16636960663,17180131327,25288523647,34360786951,6473935649833,70368206127103,281474439839743]
theorem row1460_eq : row1460.toFinset = lab421 := by decide +kernel
theorem close1460 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row1460 3000000000000000) : False := case1460_60 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close1460
