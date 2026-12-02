import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank70Tree000
import FermatRank70Tree288

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9253 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:524287∈X
  · exact n6 _c _card _cover (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9253 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9254 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:262147∈X
  · exact n5 _c _card _cover (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9254 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9255 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:155383∈X
  · exact n4 _c _card _cover (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9255 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9256 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:131071∈X
  · exact n3 _c _card _cover (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9256 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:63463∈X
  · exact n1 _c _card _cover (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n0
