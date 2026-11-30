import BinarySource8039Complete
import BinarySource8039Orders0
import BinarySource8039Orders1
import BinarySource8039Orders2
import BinarySource8039Orders3
import BinarySource8039Orders4
import BinarySource8039Orders5

namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)
set_option maxRecDepth 14000 in
theorem no_binary {n m p : ℕ} (h : Branch n 1543489 m) (mem : p∈outside n 1543489) (cap : p≤1000000000000000000) : ¬p∣seed n := by
  intro root
  have hp : p∈w.pool := FermatSource8039Window.complete h p mem cap
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp mem).1).1)
  have fresh : p≠65537 := fun e=>(mem_filter.mp (mem_sdiff.mp mem).1).2 (by simp [e])
  have mod:=FermatBinaryCongruences.other_residue h pr fresh root (fun minor _=>False.elim ((by decide : ¬1543489%3=2) minor))
  have check : ∀r∈w.pool,r%192=1 → r∈group0 ∨ r∈group1 ∨ r∈group2 ∨ r∈group3 ∨ r∈group4 ∨ r∈group5 := by decide +kernel
  rcases check p hp mod with hit|hit|hit|hit|hit|hit
  · exact exclude0 h pr hit root
  · exact exclude1 h pr hit root
  · exact exclude2 h pr hit root
  · exact exclude3 h pr hit root
  · exact exclude4 h pr hit root
  · exact exclude5 h pr hit root
end FermatSource8039Binary
