import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets25
import FermatRank60Context
import FermatRank60Tree000
import FermatRank60Tree100

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:63463∈X
  · exact n1 c (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n0
