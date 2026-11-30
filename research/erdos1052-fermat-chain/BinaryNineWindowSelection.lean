import BinaryNineWindowTree046
import BinaryRank56Initial
import BinarySource8039Complete

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
open FermatK4MultiplierWindow FermatBinaryPartition FermatOddSources
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
theorem selection {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) : covered (selected n oldPool):=by
  have c:=context (J:=(ordinary n {65537,1543489}).card)
    (fun hb p hp pb=>covers (FermatSource8039Window.complete hb p hp (by change p≤3000000000000000 at pb; omega)) pb) h bad le_rfl
  rw [←restrict_selected]
  exact FermatNineWindowBoxes.n0 c (start c.law c.sub)
end FermatNineWindowBoxes
