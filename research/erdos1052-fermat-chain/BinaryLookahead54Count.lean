import BinaryLookahead54Tree32
import BinaryFixed8039Initial

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)

open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) :
    54≤(ordinary n {65537,1543489}).card := by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h))
    h.repeats (by decide) (by decide) (by decide) (base h)
  have coreSize : core.card=10 := by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few : (ordinary n {65537,1543489}).card≤52 := by omega
  have c:=FermatFixed8039Look.context h bad few
  exact n0 c (FermatFixed8039Box.start c.law c.sub)

end FermatFixed8039FiftyFour
