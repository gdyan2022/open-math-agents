import FermatRank60Tree101

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) :
    60≤(ordinary n {65537,1543489}).card:=by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect
    (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)) h.repeats
    (by decide) (by decide) (by decide) (base h)
  have coreSize:core.card=10:=by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few:(ordinary n {65537,1543489}).card≤58:=by omega
  have c:=context h bad few (le_refl 595589187384)
  exact n0 c (FermatRank56Midwindow.start c.law c.sub)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.count
