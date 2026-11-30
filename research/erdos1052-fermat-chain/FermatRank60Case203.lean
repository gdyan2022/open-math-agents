import FermatRank60E203B000
import FermatRank60Sets07

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row203 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,395133181,3161065447,17180131327,33273350167,34360131583,34360786951,404616347647,4764716586241,70369817919487,180458891050561,1219767446077951]
theorem row203_eq : row203.toFinset = lab616 := by decide +kernel
theorem close203 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row203 3000000000000000) : False := case203_13 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close203
