import FermatRank60E103B000
import FermatRank60Sets11

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row103 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,395133181,3161065447,17180131327,33273350167,34360131583,34360786951,404616347647,4398113619967,828648012613111,980794302729343,1219767446077951]
theorem row103_eq : row103.toFinset = lab903 := by decide +kernel
theorem close103 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row103 3000000000000000) : False := case103_14 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close103
