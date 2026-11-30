import BinaryFixedPool8039LargePart00
import BinaryFixedPool8039LargePart01
import BinaryFixedPool8039LargePart02
import BinaryFixedPool8039LargePart03
import BinaryFixedPool8039LargePart04
import BinaryFixedPool8039LargePart05
import BinaryFixedPool8039LargePart06
import BinaryFixedPool8039LargePart07

namespace FermatFixedPool8039Large
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 29) : block i=true := by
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
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28

theorem pool {n m : ℕ} (h : Branch n 1543489 m) :
    ∀p∈FermatBinaryPartition.outside n 1543489, p ≤ 100000000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=29) (by decide +kernel) groups

end FermatFixedPool8039Large
