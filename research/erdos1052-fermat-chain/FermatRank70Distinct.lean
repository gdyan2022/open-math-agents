import FermatRank70Count
import FermatRank70NonminimalCount
import FermatDistinctPrimeCount

/-! The nonminimal odd multipliers admit the shorter, higher-valuation proof.
The ordinary primes, two repeated odd primes and the prime two are distinct. -/
namespace FermatRank70Distinct
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior

theorem bounds {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) :
    70≤(ordinary n {65537,u}).card ∧ 73≤n.primeFactors.card := by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have low:70≤(ordinary n {65537,1543489}).card:=by
    by_cases minimal:m=12408108071
    · exact FermatRank70Midwindow.count h bad
    · exact FermatRank70Nonminimal.count h bad minimal
  have all:=FermatDistinctPrimeCount.exact_count h (by decide)
  exact ⟨low,by omega⟩

end FermatRank70Distinct
#print axioms FermatRank70Distinct.bounds
