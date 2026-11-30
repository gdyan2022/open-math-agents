import BinaryFixedPool2851Part00
import BinaryFixedPool2851Part01
import BinaryFixedPool2851Part02
import BinaryFixedPool2851Part03
import BinaryFixedPool2851Part04

namespace FermatFixedPool2851
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 19) : block i=true := by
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
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18

theorem pool {n m : ℕ} (h : Branch n 5473921 m) :
    ∀p∈FermatBinaryPartition.outside n 5473921, p ≤ 20000000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=19) (by decide +kernel) groups

end FermatFixedPool2851
