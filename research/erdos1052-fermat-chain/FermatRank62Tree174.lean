import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatOrdinaryCountContext
import FermatRank62Tree000
import FermatRank62Tree173

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5573 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n13 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:524287∈X
  · exact n14 c (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5573 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5574 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n12 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:262147∈X
  · exact n13 c (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5574 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5575 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n11 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:155383∈X
  · exact n12 c (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5576 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:131071∈X
  · exact n11 c (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5576 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:63463∈X
  · exact n1 c (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n0
