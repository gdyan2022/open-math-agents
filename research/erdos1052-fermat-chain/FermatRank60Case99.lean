import FermatRank58Sets00
import FermatRank60E99B011

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row99 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,395133181,3161065447,17180131327,33273350167,34360131583,34360786951,404616347647,4398113619967,360917808476671]
theorem row99_eq : row99.toFinset = FermatRank58Midwindow.lab32 := by decide +kernel
theorem close99 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row99 3000000000000000) : False := case99_95 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close99
