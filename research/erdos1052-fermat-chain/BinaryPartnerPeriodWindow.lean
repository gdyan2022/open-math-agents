import BinaryPartnerPeriodPart00
import BinaryPartnerPeriodPart01
import BinaryPartnerPeriodPart02
import BinaryPartnerPeriodPart03
import BinaryPartnerPeriodPart04
import BinaryPartnerPeriodPart05
import BinaryPartnerPeriodPart06
import BinaryPartnerPeriodPart07
import BinaryPartnerPeriodPart08
import BinaryPartnerPeriodPart09
import BinaryPartnerPeriodPart10
import BinaryPartnerPeriodPart11
import BinaryPartnerPeriodPart12
import BinaryPartnerPeriodPart13
import BinaryPartnerPeriodPart14
import BinaryPartnerPeriodPart15
import BinaryPartnerPeriodPart16
import BinaryPartnerPeriodPart17
import BinaryPartnerPeriodPart18
import BinaryPartnerPeriodPart19
import BinaryPartnerPeriodPart20
import BinaryPartnerPeriodPart21

namespace FermatGlobalPeriodTable

private theorem all_blocks {i : ℕ} (cap : i < 173) : block i=true := by
  by_cases h0:i < 8
  · exact part00 (by omega) h0
  by_cases h1:i < 16
  · exact part01 (by omega) h1
  by_cases h2:i < 24
  · exact part02 (by omega) h2
  by_cases h3:i < 32
  · exact part03 (by omega) h3
  by_cases h4:i < 40
  · exact part04 (by omega) h4
  by_cases h5:i < 48
  · exact part05 (by omega) h5
  by_cases h6:i < 56
  · exact part06 (by omega) h6
  by_cases h7:i < 64
  · exact part07 (by omega) h7
  by_cases h8:i < 72
  · exact part08 (by omega) h8
  by_cases h9:i < 80
  · exact part09 (by omega) h9
  by_cases h10:i < 88
  · exact part10 (by omega) h10
  by_cases h11:i < 96
  · exact part11 (by omega) h11
  by_cases h12:i < 104
  · exact part12 (by omega) h12
  by_cases h13:i < 112
  · exact part13 (by omega) h13
  by_cases h14:i < 120
  · exact part14 (by omega) h14
  by_cases h15:i < 128
  · exact part15 (by omega) h15
  by_cases h16:i < 136
  · exact part16 (by omega) h16
  by_cases h17:i < 144
  · exact part17 (by omega) h17
  by_cases h18:i < 152
  · exact part18 (by omega) h18
  by_cases h19:i < 160
  · exact part19 (by omega) h19
  by_cases h20:i < 168
  · exact part20 (by omega) h20
  exact part21 (by omega) cap

theorem window {e y k : ℕ} (el : 193 ≤ e) (eh : e ≤ 88541)
    (rough : ∀p : ℕ,p.Prime → p∣e → 193 ≤ p) (shape : y=192*e*k+1)
    (yl : 40423 ≤ y) (yh : y < 17000000) (hit : y∣2^(16*e)+1) : (e,k)∈pairs :=
  use_block (all_blocks (by omega)) el rough shape yl yh hit

end FermatGlobalPeriodTable
#print axioms FermatGlobalPeriodTable.window
