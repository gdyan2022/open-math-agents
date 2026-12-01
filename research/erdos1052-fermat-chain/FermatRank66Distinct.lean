import FermatRank66Count
import FermatDistinctPrimeCount

/-! The period classification and the two repeated odd bases give the
total number of distinct prime divisors on the nonsquarefree branch. -/
namespace FermatRank66Distinct
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior

theorem bounds {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) :
    66≤(ordinary n {65537,u}).card ∧ 69≤n.primeFactors.card := by
  obtain ⟨rfl,_,_⟩ := FermatLastBinaryPeriod.data h bad
  have low := FermatRank66Midwindow.count h bad
  have all := FermatDistinctPrimeCount.exact_count h (by decide)
  exact ⟨low,by omega⟩

end FermatRank66Distinct
#print axioms FermatRank66Distinct.bounds
