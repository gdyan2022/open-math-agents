import FermatMiddle16Tree17
import FermatMiddleWideRow0
import FermatMiddleWideRow1
import FermatMiddleWideRow2
import FermatMiddleWideRow3
import FermatMiddleWideRow4
import FermatMiddleWideRow5
import FermatMiddleWideRow6

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem middle {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) :
    16≤(selected n w.pool.toFinset).card := by
  have c:=FermatRank56Midwindow.context (J:=(ordinary n {65537,1543489}).card)
    (fun hb p hp pb=>FermatRank56Midwindow.covers (FermatSource8039Window.complete hb p hp
      (by change p≤3000000000000000 at pb; omega)) pb) h bad le_rfl
  by_contra! small
  apply v0 c (by omega) ?_ (FermatRank56Midwindow.start c.law c.sub)
  intro j eq
  fin_cases j
  · exact FermatMiddleWindowMask.off0 h bad eq
  · exact FermatMiddleWindowMask.off1 h bad eq
  · exact FermatMiddleWindowMask.off2 h bad eq
  · exact FermatMiddleWindowMask.off3 h bad eq
  · exact FermatMiddleWindowMask.off4 h bad eq
  · exact FermatMiddleWindowMask.off5 h bad eq
  · exact FermatMiddleWindowMask.off6 h bad eq

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.middle
