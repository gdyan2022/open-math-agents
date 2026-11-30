import BinaryRank56Tree066
import BinaryRank56Initial
import BinarySource8039Complete

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) :
    56≤(ordinary n {65537,1543489}).card := by
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h))
    h.repeats (by decide) (by decide) (by decide) (base h)
  have coreSize : core.card=10 := by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few : (ordinary n {65537,1543489}).card≤54 := by omega
  have c:=context (fun hb p hp pb=>covers (FermatSource8039Window.complete hb p hp (by change p≤3000000000000000 at pb; omega)) pb) h bad few
  exact n0 c (start c.law c.sub)
end FermatRank56Midwindow
