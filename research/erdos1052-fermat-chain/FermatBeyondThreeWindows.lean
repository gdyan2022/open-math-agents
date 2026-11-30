import FermatWindowRankByPrefix
import BinarySource8039Complete
import BinaryRank56Window
import BinaryFixedPool8039LargeComplete

/-! Ordinary primes above three complete cutoffs at partner 1543489.
Only the list lengths, exponent bit budgets and existing completeness
proofs enter the numerical comparison. -/
namespace FermatBeyondThreeWindows
open FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)

private theorem floor {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    198529729136≤n.factorization 2:=by
  by_contra! small
  exact bad (FermatLastBinaryPeriod.squarefree_below h small)

theorem at14 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    23≤(far n y 100000000000000).card:=
  from_pool (k:=191) (L:=47) (c:=6) FermatFixedPool8039Large.w.pool h (by decide)
    (FermatFixedPool8039Large.pool h) (by decide +kernel) (by decide) (by decide)
    (lt_of_lt_of_le (by decide) (floor h bad))

set_option maxRecDepth 12000 in
theorem at3e15 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    22≤(far n y 3000000000000000).card:=
  from_pool (k:=371) (L:=52) (c:=6) FermatRank56Midwindow.w.pool h (by decide)
    (fun p hp pb=>FermatRank56Midwindow.covers
      (FermatSource8039Window.complete h p hp (by omega)) pb)
    (by decide +kernel) (by decide) (by decide)
    (lt_of_lt_of_le (by decide) (floor h bad))

set_option maxRecDepth 12000 in
theorem at18 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    20≤(far n y 1000000000000000000).card:=
  from_pool (k:=1077) (L:=60) (c:=6) FermatSource8039Window.w.pool h (by decide)
    (FermatSource8039Window.complete h) (by decide +kernel) (by decide) (by decide)
    (lt_of_lt_of_le (by decide) (floor h bad))

end FermatBeyondThreeWindows
#print axioms FermatBeyondThreeWindows.at14
#print axioms FermatBeyondThreeWindows.at3e15
#print axioms FermatBeyondThreeWindows.at18
