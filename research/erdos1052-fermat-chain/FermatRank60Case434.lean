import FermatRank58Sets00
import FermatRank60E434B000

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row434 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70368206127103,1219767446077951]
theorem row434_eq : row434.toFinset = FermatRank58Midwindow.lab34 := by decide +kernel
theorem close434 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row434 3000000000000000) : False := case434_7 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close434
