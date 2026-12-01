import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Sets00
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank68Tree000
import FermatRank68Tree247
import FermatRank68Tree258

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:16777183∈X
  · exact n7935 _c _card _cover (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8298 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8299 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set768) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:12347911∈X
  · exact n7934 _c _card _cover (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8299 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8300 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set780) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set781) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4194271∈X
  · exact n7933 _c _card _cover (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8300 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:3086977∈X
  · exact n11 _c _card _cover (admitChoice h (req 3086977 hp) (FermatRank56Midwindow.kill3086977 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7932 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1027) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1048573∈X
  · exact n9 _c _card _cover (admitChoice h (req 1048573 hp) (FermatRank56Midwindow.kill1048573 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1015423∈X
  · exact n7 _c _card _cover (admitChoice h (req 1015423 hp) (FermatRank56Midwindow.kill1015423 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8301 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:524287∈X
  · exact n6 _c _card _cover (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8301 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8302 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:262147∈X
  · exact n5 _c _card _cover (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8302 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8303 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:155383∈X
  · exact n4 _c _card _cover (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8303 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8304 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:131071∈X
  · exact n3 _c _card _cover (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8304 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:63463∈X
  · exact n1 _c _card _cover (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n0
