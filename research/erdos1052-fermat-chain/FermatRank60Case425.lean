import FermatRank58Sets01
import FermatRank60E425B001

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row425 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70368206127103,828652498124287,1899534375366751]
theorem row425_eq : row425.toFinset = FermatRank58Midwindow.lab49 := by decide +kernel
theorem close425 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row425 3000000000000000) : False := case425_43 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close425
