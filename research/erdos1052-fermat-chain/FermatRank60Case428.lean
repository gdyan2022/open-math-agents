import BinaryRank56Sets09
import FermatRank60E428B001

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row428 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,1073758207,7482723967,25288523647,34360786951,25895446249471,70368206127103,828652498124287]
theorem row428_eq : row428.toFinset = FermatRank56Midwindow.set399 := by decide +kernel
theorem close428 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row428 3000000000000000) : False := case428_24 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close428
