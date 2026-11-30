import BinaryChildSieveClash01
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets14
import BinaryChildSieveSets31
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets07
import FermatRank60Sets19
import FermatRank62Sets00
import FermatRank62Sets09
import FermatRank62Sets24
import FermatRank64Extra429
import FermatRank64NineGate
import FermatRank64Sets11
import FermatRank64Tree123
import FermatRank64Tree124
import FermatRank64Tree126
import FermatRank64Tree128

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4185 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 lab913) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s407 lab913 h 721835618979967 38 21536877629243446143634205414028284381931700701792916235339165912072107214889675568602829653141329901780992 10768438814621967903025353656232084263295082163085772891319109134713363077858528515509010852391874740778747 [1671358312034341,1732969007600286,1803129824842381,1883753306833288,1977368366759422,2087390349622698,2218546724381546,2377574158037854,2574412809980644]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4183 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank62Midwindow.lab1980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4184 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4185 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4179 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank62Midwindow.lab1984) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4180 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4183 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4175 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank62Midwindow.lab1990) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4176 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4179 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4169 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatRank60Midwindow.lab1524) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4170 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4175 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4155 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatWindowSuccessorSieve.s1256) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n4156 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4169 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4085 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatWindowSuccessorSieve.s1259) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4086 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4155 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4021 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatWindowSuccessorSieve.s1262) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4022 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4085 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4003 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatWindowSuccessorSieve.s1266) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n4004 c card cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4021 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3995 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s407 FermatWindowSuccessorSieve.s1270) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61298357828293∈X
  · exact n3996 c card cover (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4003 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4189 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab46 FermatWindowSuccessorSieve.s569) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4191 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab65 FermatRank60Midwindow.lab591) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4194 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab73 FermatRank60Midwindow.lab608) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4196 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab731 FermatRank62Midwindow.lab731) : False:=by
  exact c.completeState row4196 (by simpa only [same4196] using h) (close4196)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4197 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab113 FermatRank60Midwindow.lab113) : False:=by
  exact c.completeState row4197 (by simpa only [same4197] using h) (close4197)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4195 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab113 FermatRank62Midwindow.lab731) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4196 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4197 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4193 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab113 FermatRank60Midwindow.lab608) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4194 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4195 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4199 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab168 FermatRank60Midwindow.lab603) : False:=by
  exact c.finish FermatRank60Midwindow.lab168 FermatRank60Midwindow.lab603 h 1219767446077951 36 16620713245584186053541331298641139921844737415670721822657457881546125356063252874972579665970134559392354271232 8310356622792134253420035363659946449636688681066928816902713668559337925343782827223718035880561143857097612781 [7256782760529001,8451967416267179,10237204249374042,13192660329453291,19029920572262467,35973975872194423,715893970620881265]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4200 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s457 FermatRank60Midwindow.lab581) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s457 FermatRank60Midwindow.lab581 h 1219767446077951 37 1346034312974062825645447691775025601238876452607592427177765591587154602013948016067216843298699776884736 673017156487039165646449480024660946927883465188191801419676546234130965282974719089932191912310196144861 [3211943889254832,3364588036693859,3542564966603054,3752751663066364,4004761914409718,4312458173343413,4696590113215817,5189678408709476]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4198 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s457 FermatRank60Midwindow.lab603) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4199 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4200 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4192 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s457 FermatRank60Midwindow.lab608) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n4193 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4198 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4190 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s457 FermatRank60Midwindow.lab611) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n4191 c card cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4192 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4188 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s457 FermatWindowSuccessorSieve.s569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4189 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4190 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4203 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab71 FermatRank60Midwindow.lab592) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4206 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab188 FermatRank60Midwindow.lab609) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4208 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab598 FermatRank60Midwindow.lab598) : False:=by
  exact c.completeState row4208 (by simpa only [same4208] using h) (close4208)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4209 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab132 FermatRank60Midwindow.lab132) : False:=by
  exact c.completeState row4209 (by simpa only [same4209] using h) (close4209)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4207 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab132 FermatRank60Midwindow.lab598) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n4208 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4209 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4205 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab132 FermatRank60Midwindow.lab609) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4206 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4207 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4211 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab176 FermatRank60Midwindow.lab606) : False:=by
  exact c.finish FermatRank60Midwindow.lab176 FermatRank60Midwindow.lab606 h 1219767446077951 36 8923313635130169764994565974581611618778632650840572691181582886362221915834920170840702595634665133006001945589609136128 4461656817565107017676110762392111836989387933274367479467133666548197479614655004758642228273758709910621448628554179243 [7256306654762562,8451303123321171,10236201049542173,13190943842508766,19026237704648526,35960392820154924,710376220141229229]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4212 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab36 FermatRank60Midwindow.lab585) : False:=by
  exact c.finish FermatRank60Midwindow.lab36 FermatRank60Midwindow.lab585 h 1219767446077951 37 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951389374982784617533586124546827762172332458144973229382263899394761631479258315096073764185770936487483 [3211853134769880,3364485685179515,3542448258909346,3752616843997034,4004603728243103,4312269014366879,4696358518630536,5189386207925204]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4210 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab36 FermatRank60Midwindow.lab606) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4211 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4212 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n4210
