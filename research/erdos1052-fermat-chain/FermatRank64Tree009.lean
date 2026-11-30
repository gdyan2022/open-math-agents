import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets16
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets23
import FermatRank64Extra040
import FermatRank64Extra041
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab770 FermatRank60Midwindow.lab770) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n340 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab585 FermatRank62Midwindow.lab585) : False:=by
  exact c.completeState row340 (by simpa only [same340] using h) (close340)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab585 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n339 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n340 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n342 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1086 FermatRank62Midwindow.lab1086) : False:=by
  exact c.completeState row342 (by simpa only [same342] using h) (close342)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n343 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab512 FermatRank62Midwindow.lab512) : False:=by
  exact c.completeState row343 (by simpa only [same343] using h) (close343)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n341 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab512 FermatRank62Midwindow.lab1086) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n342 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n343 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n337 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab512 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n338 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n341 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n346 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1147 FermatRank62Midwindow.lab1147) : False:=by
  exact c.completeState row346 (by simpa only [same346] using h) (close346)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n347 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab575 FermatRank62Midwindow.lab575) : False:=by
  exact c.finish FermatRank62Midwindow.lab575 FermatRank62Midwindow.lab575 h 3000000000000001 36 26269581380314613501536722846523713962832088994791615237459698696324861419217627255540277264433742869444552193791599050752 13134790690157338559421764942697411210067818397083705769164521928056574755733179571051104825608063916506497313688125906063 [14865529164253961,16759429116201968,19372741503494471,23211485455820413,29401586997193466,41057248475632026,71138941514743735]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n345 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab575 FermatRank62Midwindow.lab1147) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n346 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n347 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n349 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1005 FermatRank62Midwindow.lab1005) : False:=by
  exact c.finish FermatRank62Midwindow.lab1005 FermatRank62Midwindow.lab1005 h 3000000000000001 36 2594995833287707038647898547818114607409775245470842586320091704389872897733554961601702848934628694260230554946764891343753838592 1297497916643857163562962095773942870946025896286679859040459614816014029100197062327891707442823682170400486590371928544212129833 [12817470213900621,14139510427848626,15873016648180167,18245485758519048,21690015094142010,27145361505734724,37098108673527547]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n350 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab483) : False:=by
  exact c.finish FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab483 h 3000000000000001 37 2127451295434775814853290406226065909996126389205852393300154608837904045576096367996490197244177223602221346717696 1063725647717391767149804463737793886977699456493677573280079942632981629427756929440440753520496795577477840704983 [10197065266484799,10925108993024195,11817025312808301,12935158873739235,14378072338160883,16311315312731860,19035981457558500,23163132086950983]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n348 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank62Midwindow.lab1005) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n349 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n350 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n344 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank62Midwindow.lab1147) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n345 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n348 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n337 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n344 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n355 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1416 FermatRank62Midwindow.lab1416) : False:=by
  exact c.finish FermatRank62Midwindow.lab1416 FermatRank62Midwindow.lab1416 h 3000000000000001 34 1025368966073704870240155208108347877702734485467275610295452678327557255436765955616678586521410843820807423750202162016071492755079036928 512684483036853313531571190305659546608837648908976908354843566688774544594473103808633100550034556152341524344054178870246154742473199471 [19844085090561751,23912635214776471,30572560206165266,43456508586192439,78942473797220374]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n356 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab686 FermatRank62Midwindow.lab686) : False:=by
  exact c.finish FermatRank62Midwindow.lab686 FermatRank62Midwindow.lab686 h 3000000000000001 35 840626604170067632049175131088758846810626847833331687598710358282395565414964072177288872461879771822225670201331169624064 420313302085034880756065559332728314339102425986477372463645557095693230833532772255940652001883092056338364874816102437521 [13816596838759044,15455585432157522,17679973519078354,20871580240197249,25836520567638775,34621298222484596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n354 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab686 FermatRank62Midwindow.lab1416) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n355 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n356 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n358 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab553 FermatRank62Midwindow.lab1854) : False:=by
  exact c.finish lab553 FermatRank62Midwindow.lab1854 h 2887385612654527 35 8010695047450819298751212563346467794552613167713090705433224049434041058099734028255301457198522217350057998048454390750558537149054976 4005347523725420595744753637250407492500897625015612696285210738539487105717143180901288299180266046070832835369335261872370169230042281 [12806727184443265,14246180494293133,16174325581023559,18890909122438196,23003817601139973,29961997936673172]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n359 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab581 lab827) : False:=by
  exact c.finish FermatRank62Midwindow.lab581 lab827 h 2887385612654527 36 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539338353905076815130179207688647419105719387528646019105384142119381813407520934480929229281226383063870015831 [10132946856758334,10915556279204236,11887700615417759,13127719408496299,14764023746775811,17022709005687586,20342256002022717]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n357 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab581 FermatRank62Midwindow.lab1854) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n358 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n359 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n353 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab581 FermatRank60Midwindow.lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n354 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n357 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n362 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1412 FermatRank62Midwindow.lab1412) : False:=by
  exact c.finish FermatRank62Midwindow.lab1412 FermatRank62Midwindow.lab1412 h 3000000000000001 35 83039866665206625236732753530179667437112807855066962762242934540475932727473758771254491165908118216327377758296476523000122834944 41519933332603433862463553562077581322101559187742769075291666460814535789961676584255165569238997026736188901273296103910390557111 [11985718896665799,13143608841116846,14644048202946648,16665434951941171,19536067911781550,23933460435373454]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n363 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab682 FermatRank62Midwindow.lab682) : False:=by
  exact c.finish FermatRank62Midwindow.lab682 FermatRank62Midwindow.lab682 h 3000000000000001 36 68078441453912826075305292999234109119876044454587276585604947482812929458435083775887686311813671155271083094966272 34039220726956540343327513501926053466025130657579989321507641476450498441348699332523089083629708305543817168857161 [9625744865267296,10274062146328972,11063013601875276,12043926129140316,13296562930320339,14951982605970075,17241673516747655]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n361 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab682 FermatRank62Midwindow.lab1412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n362 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n363 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n365 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab465 FermatRank62Midwindow.lab1850) : False:=by
  exact c.finish lab465 FermatRank62Midwindow.lab1850 h 2887385612654527 36 648748958321926759661974636954528651852443811367710646580022926097468224433388740400425712233657173565057638736691222835938459648 324374479160964657776805034081144105428995782120982249252517087471655123012117003879444633444739534881266232746000414184635580321 [9137696675332328,9740107178055996,10471025047345173,11376480016536952,12527465400610088,14039515835849341,16114137201751672]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n366 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab489 lab822) : False:=by
  exact c.finish FermatRank60Midwindow.lab489 lab822 h 2887385612654527 37 531862823858693953713322601556516477499031597301463098325038652209476011394024091999122549311044305900555336679424 265931411929348242571068263470024402687038025695206943661578922812382864987502664643833930646717748321858343435871 [7773840755275461,8157312831788845,8606097538310674,9138434105114993,9780050159326003,10568444400297661,11560488036879110,12846790411004468]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n364 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab489 FermatRank62Midwindow.lab1850) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n365 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n366 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n360 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab489 FermatRank62Midwindow.lab1874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n361 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n364 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n352 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab489 FermatRank60Midwindow.lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n353 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n360 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n370 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab670 lab670) : False:=by
  exact c.finish lab670 lab670 h 3000000000000001 35 8010695047450819298751212563346467794552613167713090705433224049434041058099734028255301457198522217350057998048454390750558537149054976 4005347523725423079360745004316700295143541475208604308380533544724983397538461404143729397464940204514111618103623876979773365361450513 [10438370696791651,11259469817919304,12284339861551056,13599580800354322,15348963351370789,17789932514027250]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n371 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab315 lab315) : False:=by
  exact c.finish lab315 lab315 h 3000000000000001 36 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539340390044014079690711268267091333027686223296446604734852128733377383361347632698290420842767090464315719663 [8627213552057827,9115749445554871,9697175897710464,10400769675361673,11269554884124735,12369445277789904,13806801637871412]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n371
