import FermatRank62Tree174

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) :
    62≤(ordinary n {65537,1543489}).card:=by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect
    (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)) h.repeats
    (by decide) (by decide) (by decide) (base h)
  have coreSize:core.card=10:=by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few:(ordinary n {65537,1543489}).card≤60:=by omega
  have c:=FermatOrdinaryCountContext.context (v:=3200) (A:=595589187300) h bad few (by decide) (by decide)
  exact n0 c (FermatRank56Midwindow.start c.law c.sub)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.count
