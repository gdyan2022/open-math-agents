import FermatRank60E550B000
import FermatRank60Sets05

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row550 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,51791682765247,70368206127103,70369817919487,281474439839743,323137607512171]
theorem row550_eq : row550.toFinset = lab477 := by decide +kernel
theorem close550 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row550 3000000000000000) : False := case550_6 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close550
