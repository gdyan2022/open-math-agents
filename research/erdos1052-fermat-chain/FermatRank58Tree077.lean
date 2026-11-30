import BinaryChildSieveSets00
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets24
import BinaryChildSieveSets28
import BinaryChildSieveSets29
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets02
import FermatRank58Context
import FermatRank58Tree076

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1256 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s981) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n1257 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1258 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1254 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s983) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n1255 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1256 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1252 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s985) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1253 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1254 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1250 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s990) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1251 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1252 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1248 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s993) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1249 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1250 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1261 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s38 FermatWindowSuccessorSieve.s1150) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1263 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s82 FermatWindowSuccessorSieve.s1166) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1265 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s125 FermatWindowSuccessorSieve.s1164) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s125 FermatWindowSuccessorSieve.s1164 h 47855917695 32 68969822757101677051380243842341327175763622693017338308637121898039474075024443570126848 34484911379271437211074864408223477143475252513777702376262365571310787060953058800269083 [1531389366256,147605053713776635632790]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1266 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1163) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1264 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n1265 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1266 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1262 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1166) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1263 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1264 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1260 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1261 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1262 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1269 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s88 FermatWindowSuccessorSieve.s1149) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s88 FermatWindowSuccessorSieve.s1149 h 35439602443 32 263090965321812837113583210488029757263915925507967352178869411402176605945203785728 131545482664618240179938650778260093055628140289532520801799533360864062776676594981 [1134067278184,52441149835402292083015]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1270 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s28 FermatWindowSuccessorSieve.s1148) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s28 FermatWindowSuccessorSieve.s1148 h 34360786951 33 15313676030696570302351486802792253792945855967089342623380754834365874176 7656838016010018139248339796946424881984148076677418800140906126663863003 [381839290291,558261074127,1098593096688]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1268 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s28 FermatWindowSuccessorSieve.s1149) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1269 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1270 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1271 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set104 FermatWindowSuccessorSieve.s1165) : False:=by
  exact c.finish FermatRank56Midwindow.set104 FermatWindowSuccessorSieve.s1165 h 17180131327 34 467336304647722482371566369714119073271052733370646442363914637279232 233668152389948691227722958271295077695208524288787665960074983333043 [120215217506,146915235570,192293195039,286491185383]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1271
