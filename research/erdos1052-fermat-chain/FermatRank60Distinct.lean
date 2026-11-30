import FermatRank60Count
import FermatDistinctPrimeCount

/-! Counting the three other prime divisors of the period-8039 branch. -/
namespace FermatRank60Distinct
open FermatK4MultiplierWindow FermatBinaryPartition

theorem bound {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    max 63 (53+8*(m.primeFactorsList.length-2))≤n.primeFactors.card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have total:=FermatDistinctPrimeCount.exact_count h (by decide)
  have low:=FermatRank60Midwindow.count h bad
  have grow:=FermatMultiplierConsequences.ordinary_bound h bad
  omega

end FermatRank60Distinct
#print axioms FermatRank60Distinct.bound
