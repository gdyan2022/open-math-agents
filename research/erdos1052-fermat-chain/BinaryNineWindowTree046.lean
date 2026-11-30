import BinaryNineWindowBoxes
import BinaryNineWindowTree000
import BinaryNineWindowTree045
import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set0 set1037) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:63463∈X
  · exact FermatNineWindowBoxes.n1 c (admitChoice h (req 63463 hp) (kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n10 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
