import FermatRank58Sets01
import FermatRank60E463B000

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row463 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,828652498124287,2325376196328721]
theorem row463_eq : row463.toFinset = FermatRank58Midwindow.lab56 := by decide +kernel
theorem close463 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row463 3000000000000000) : False := case463_23 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close463
