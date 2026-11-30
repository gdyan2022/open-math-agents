import FermatRank64Count
import FermatDistinctPrimeCount

/-! The period classification and the two repeated odd bases give the
total number of distinct prime divisors on the nonsquarefree branch. -/
namespace FermatRank64Distinct
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior

theorem bounds {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) :
    64≤(ordinary n {65537,u}).card ∧ 67≤n.primeFactors.card := by
  obtain ⟨rfl,_,_⟩ := FermatLastBinaryPeriod.data h bad
  have low := FermatRank64Midwindow.count h bad
  have all := FermatDistinctPrimeCount.exact_count h (by decide)
  exact ⟨low,by omega⟩

end FermatRank64Distinct
#print axioms FermatRank64Distinct.bounds
