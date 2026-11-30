import FermatRank60E1264B000
import FermatRank60Sets06

/-! The possible next ordinary primes from an exact finite prefix. -/
namespace FermatRank60Midwindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatFixed8039Phase (y)
def row1264 : List ℕ := [131071,155383,262147,524287,3086977,12347911,67108351,197566591,536866807,2079620083,2147483647,16636960663,17180131327,25288523647,34360786951,6473861562367,61299643920583,828652498124287]
theorem row1264_eq : row1264.toFinset = lab526 := by decide +kernel
theorem close1264 {n m : ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (few:(ordinary n {65537,y}).card≤58)
    (st:State n row1264 3000000000000000) : False := case1264_23 h bad few st
end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.close1264
