import FermatMultiplierConsequences
import FermatRank70NonminimalTree138

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) (extra:m≠12408108071) :
    70≤(ordinary n {65537,1543489}).card:=by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect
    (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)) h.repeats
    (by decide) (by decide) (by decide) (base h)
  have coreSize:core.card=10:=by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few:(ordinary n {65537,1543489}).card≤68:=by omega
  have c:=FermatVariableOrdinaryContext.context (v:=3536) (A:=131426680645664) h bad (FermatMultiplierConsequences.nonminimal h bad extra).1 few (by decide) (by decide)
  have cover:=FermatNineWindowBoxes.selection h bad
  rw [←FermatNineWindowBoxes.restrict_selected] at cover
  exact n0 c (FermatMiddleCardQuota.middle h bad) cover (FermatRank56Midwindow.start c.law c.sub)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.count
