import BinaryFixed1021Initial
import BinaryFixed1021Tree30
import FermatFixed1021Elimination

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

open FermatK4MultiplierWindow FermatBinaryPartition
theorem boxes {n m : ℕ} (h : Branch n 784129 m) (bad : ¬Squarefree (seed n)) : goalBox (selected n w.pool.toFinset) := by
  have c:=context h bad
  have hs:=start c.law c.sub
  have eq1 : (∅:Finset ℕ)=set0 := by decide +kernel
  have eq2 : initially=set453 := by decide +kernel
  rw [eq1,eq2] at hs
  exact node0 c hs
theorem impossible {n m : ℕ} (h : Branch n 784129 m) (bad : ¬Squarefree (seed n)) : False := by
  obtain ⟨a,e,f⟩:=powers h bad
  have box:=boxes h bad
  exact FermatFixed1021Elimination.excluded h w.pool.toFinset (legal h)
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) box.lower box.upper a e f
end FermatFixed1021Box
