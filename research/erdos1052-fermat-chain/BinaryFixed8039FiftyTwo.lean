import BinaryFixed8039Initial
import BinaryFixed8039Tree28

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem count {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) :
    52≤(ordinary n {65537,1543489}).card := by
  obtain ⟨k,kv⟩:=FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h))
    h.repeats (by decide) (by decide) (by decide) (base h)
  have cs : core.card=10 := by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  by_contra! low
  have few : (ordinary n {65537,1543489}).card≤50 := by omega
  have c:=context h bad few
  have hs:=start c.law c.sub
  have eq1 : (∅:Finset ℕ)=set0 := by decide +kernel
  have eq2 : initially=set442 := by decide +kernel
  rw [eq1,eq2] at hs
  exact node0 c hs
end FermatFixed8039Box
