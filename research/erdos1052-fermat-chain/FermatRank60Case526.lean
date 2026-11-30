import FermatRank60E526B000
import FermatRank60Sets07

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row526 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,51791682765247,70368206127103,70369817919487,166840907614207,1219767446077951]
theorem row526_eq : row526.toFinset = lab613 := by decide +kernel
theorem close526 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row526 3000000000000000) : False := case526_23 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close526
