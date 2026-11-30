import BinaryFixedPool8039Part00
import BinaryFixedPool8039Part01
import BinaryFixedPool8039Part02

namespace FermatFixedPool8039
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 11) : block i=true := by
  interval_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10

theorem pool {n m : ℕ} (h : Branch n 1543489 m) :
    ∀p∈FermatBinaryPartition.outside n 1543489, p ≤ 1000000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=11) (by decide +kernel) groups

end FermatFixedPool8039
