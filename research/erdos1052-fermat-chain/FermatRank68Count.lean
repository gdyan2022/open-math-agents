import FermatRank68Tree259

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) :
    68≤(ordinary n {65537,1543489}).card:=by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect
    (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)) h.repeats
    (by decide) (by decide) (by decide) (base h)
  have coreSize:core.card=10:=by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few:(ordinary n {65537,1543489}).card≤66:=by omega
  have c:=FermatErasedOrdinaryContext.context (v:=3500) (A:=397059458144) h bad few (by decide) (by decide)
  have cover:=FermatNineWindowBoxes.selection h bad
  rw [←FermatNineWindowBoxes.restrict_selected] at cover
  exact n0 c (FermatMiddleCardQuota.middle h bad) cover (FermatRank56Midwindow.start c.law c.sub)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.count
