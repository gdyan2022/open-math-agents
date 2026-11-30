import BinaryChildSieveSets10
import FermatRank60E1036B002

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row1036 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,2079620083,2147483647,16636960663,17180131327,25288523647,34360131583,7674622441183,45114726186247,51791682765247]
theorem row1036_eq : row1036.toFinset = FermatWindowSuccessorSieve.s411 := by decide +kernel
theorem close1036 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row1036 3000000000000000) : False := case1036_64 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close1036
