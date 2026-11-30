import BinaryFixed8039Initial
import BinaryRankFreeTree28

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
open FermatK4MultiplierWindow FermatBinaryPartition
theorem selection {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)) :
    covered (selected n w.pool.toFinset):=by
  have c:=abundance h bad
  have hs:=start c.law c.sub
  have eq1 : (∅:Finset ℕ)=set0 := by decide +kernel
  have eq2 : initially=set442 := by decide +kernel
  rw [eq1,eq2] at hs
  exact case0 c hs
end FermatRankFreeBoxes
