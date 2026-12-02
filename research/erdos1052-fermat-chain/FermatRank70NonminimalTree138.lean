import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets25
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank70NonminimalTree000
import FermatRank70NonminimalTree137
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:63463∈X
  · exact n1 _c _card _cover (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n0
