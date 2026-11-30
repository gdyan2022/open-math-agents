import BinaryFixedPool1021Part00
import BinaryFixedPool1021Part01
import BinaryFixedPool1021Part02
import BinaryFixedPool1021Part03
import BinaryFixedPool1021Part04
import BinaryFixedPool1021Part05
import BinaryFixedPool1021Part06
import BinaryFixedPool1021Part07

namespace FermatFixedPool1021
open FermatOrdinaryPool FermatK4MultiplierWindow

private theorem groups (i : ℕ) (hi : i < 31) : block i=true := by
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
  · exact group29
  · exact group30

theorem pool {n m : ℕ} (h : Branch n 784129 m) :
    ∀p∈FermatBinaryPartition.outside n 784129, p ≤ 100000000000000 → p∈w.pool := by
  apply FermatOrdinaryPool.complete (w:=w) (by decide) ?_ product_table ?_ h
  · exact (by decide +kernel : w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty)
  · exact FermatBinaryOrderCheck.transfer (count:=31) (by decide +kernel) groups

end FermatFixedPool1021
