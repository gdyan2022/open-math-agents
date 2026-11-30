import FermatPureWindowDenominator
import FermatWindowRankByPrefix

/-! Cancelling ordinary child factors in the entire small-prime prefix
sharpens the three cutoff counts without listing large ordinary primes. -/
namespace FermatReducedThreeWindows
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix

theorem threshold {n m W J H L:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (low:19423≤W) (wide:W≤1000000000000000000) (bits:W≤2^L)
    (size:(FermatPureWindowDenominator.pure.filter (·≤W)).card≤H) (scale:2*(J+2)≤2^6)
    (bound:(L*H+6)*2^(J+1)<198529729136) : J≤(far n y W).card:=by
  have a:198529729136≤n.factorization 2:=by by_contra! t; exact bad (FermatLastBinaryPeriod.squarefree_below h t)
  exact reduced h low (FermatPureWindowDenominator.reduced h (by omega) wide size bits) scale (bound.trans_le a)

theorem at14 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 26≤(far n y 100000000000000).card:=
  threshold (H:=17) (L:=47) h b (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
theorem at3e15 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 26≤(far n y 3000000000000000).card:=
  threshold (H:=18) (L:=52) h b (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
theorem at18 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 25≤(far n y 1000000000000000000).card:=
  threshold (H:=26) (L:=60) h b (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
end FermatReducedThreeWindows
#print axioms FermatReducedThreeWindows.at14
#print axioms FermatReducedThreeWindows.at3e15
#print axioms FermatReducedThreeWindows.at18
