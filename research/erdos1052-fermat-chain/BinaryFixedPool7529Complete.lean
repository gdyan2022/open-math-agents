import BinaryFixedPool7529Part00
import BinaryFixedPool7529Part01

namespace FermatFixedPool7529
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 6) : block i=true := by
  interval_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5

theorem pool {n m : ℕ} (h : Branch n 1445569 m) :
    ∀p∈FermatBinaryPartition.outside n 1445569, p ≤ 64000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=6) (by decide +kernel) groups

end FermatFixedPool7529
