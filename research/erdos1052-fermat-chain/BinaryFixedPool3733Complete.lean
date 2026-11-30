import BinaryFixedPool3733Part00
import BinaryFixedPool3733Part01

namespace FermatFixedPool3733
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 7) : block i=true := by
  interval_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6

theorem pool {n m : ℕ} (h : Branch n 1433473 m) :
    ∀p∈FermatBinaryPartition.outside n 1433473, p ≤ 200000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=7) (by decide +kernel) groups

end FermatFixedPool3733
