import BinaryChildSieveSets10
import BinaryChildSieveSets33
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets19
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets22
import FermatRank62Sets25
import FermatRank64Extra350
import FermatRank64NineGate
import FermatRank64Tree094
import FermatRank64Tree095

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3130 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1816 FermatRank62Midwindow.lab1816) : False:=by
  exact c.completeState row3130 (by simpa only [same3130] using h) (close3130)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1172 FermatRank62Midwindow.lab1172) : False:=by
  exact c.completeState row3131 (by simpa only [same3131] using h) (close3131)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1172 FermatRank62Midwindow.lab1816) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887375299825517∈X
  · exact n3130 c card cover (admitChoice h (req 2887375299825517 hp) (FermatRank60Midwindow.kill2887375299825517 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3131 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3132 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab589 FermatRank62Midwindow.lab1812) : False:=by
  exact c.finish FermatRank62Midwindow.lab589 FermatRank62Midwindow.lab1812 h 2887375299825517 37 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010477903697033063816371302494892995098561406543707669786247915577400639223809476864379921103 [15038203072049317,17028804373972326,19799406703392171,23920172471252659,30695985987659636,43912383279717806,81069378566605994,832103192948189571]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab589 FermatRank62Midwindow.lab1816) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3129 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3132 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3124 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab589 FermatRank62Midwindow.lab1820) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n3125 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3128 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1392 FermatRank62Midwindow.lab1392) : False:=by
  exact c.completeState row3135 (by simpa only [same3135] using h) (close3135)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3136 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab662 FermatRank62Midwindow.lab662) : False:=by
  exact c.finish FermatRank62Midwindow.lab662 FermatRank62Midwindow.lab662 h 3000000000000001 37 3488290005238943265926605740047452495583386606856524217996410966549562975865582498008646237967876096 1744145002619476250756452034645690392754176787410544000488144489335971413046660864873892209634799321 [13974936298000913,15555703470803295,17668465505803100,20636113770698358,25109116070753736,32622091043064151,47869273646538476,95461229550053920]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3134 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab662 FermatRank62Midwindow.lab1392) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3135 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3136 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3138 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab709 FermatRank62Midwindow.lab2005) : False:=by
  exact c.finish FermatRank62Midwindow.lab709 FermatRank62Midwindow.lab2005 h 2887375299825517 37 33241426491168372107082662597282279843689474831341443645314915763092250712126505749945159331940269118784708542464 16620713245584233378536096667419238912704697565545353118363139333923768911355226988926591787305962210326344412081 [12994536885540943,14394155326638792,16243712802921799,18801727154911070,22571677347941046,28682216209465563,40294351741703598,70921433721876036]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank62Midwindow.lab2003) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s437 FermatRank62Midwindow.lab2003 h 2887375299825517 38 27252265665929244265051607344120722621745207866066595453096960676168460748949863265692548734124032 13626132832964672101991536108266408580254258359921792358564778173118489578039179451776301717975631 [10362188990076542,11141747512605055,12102841010223565,13317236416966821,14900271555133378,17049837617413453,20136335560849147,24943039390295908,33463603616540497]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank62Midwindow.lab2005) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3138 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3139 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank62Midwindow.lab2006) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n3134 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3137 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3123 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1565) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n3124 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3133 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3107 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1571) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3108 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3123 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3095 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1572) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3096 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3107 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3093 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1573) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3094 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3095 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3091 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1574) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3092 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3093 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3089 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3090 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3091 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3087 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1576) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n3088 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3089 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3085 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatRank60Midwindow.lab1577) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n3086 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3087 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3083 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatWindowSuccessorSieve.s1324) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n3084 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3085 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3142 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab124 FermatRank60Midwindow.lab1327) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab209 FermatRank60Midwindow.lab1581) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3146 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab248 FermatRank60Midwindow.lab847) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3148 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab310 FermatRank60Midwindow.lab1323) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3150 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab375 FermatRank60Midwindow.lab868) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3153 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab510 FermatRank60Midwindow.lab1070) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3155 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab553 FermatRank60Midwindow.lab891) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3157 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab567 FermatRank60Midwindow.lab902) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3159 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab676 FermatRank60Midwindow.lab1561) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3161 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1313 FermatRank60Midwindow.lab1313) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3161
