import FermatRank58Sets00
import FermatRank60E470B000

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row470 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70369817919487,1219767446077951]
theorem row470_eq : row470.toFinset = FermatRank58Midwindow.lab35 := by decide +kernel
theorem close470 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row470 3000000000000000) : False := case470_7 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close470
