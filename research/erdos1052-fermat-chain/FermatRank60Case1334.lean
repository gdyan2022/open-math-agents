import FermatRank60E1334B005
import FermatRank60Sets05

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row1334 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,2079620083,2147483647,16636960663,17180131327,25288523647,34360786951,6473861562367,70369817919487,281474439839743]
theorem row1334_eq : row1334.toFinset = lab427 := by decide +kernel
theorem close1334 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row1334 3000000000000000) : False := case1334_124 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close1334
