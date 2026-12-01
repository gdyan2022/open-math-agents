import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets20
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank66Tree040

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1350 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab353 FermatRank60Midwindow.lab1099) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1351 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1354 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1362 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab251 FermatRank62Midwindow.lab869) : False:=by
  exact _c.finish FermatRank62Midwindow.lab251 FermatRank62Midwindow.lab869 h 1219767446077951 39 13625717005908900705830633945048991907766367414422071834638550046808204487877158683745766336364544 6812858502954507687983950179523859159705165893449881616380244757718686238663145159193104487454407 [4634187905398936,5002708316550578,5460402562225780,6044092889492046,6814110557099920,7876620675313800,9437352044442469,11954058358224847,16692811996526227,28922399239506897]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1364 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab45 lab366) : False:=by
  exact _c.finish lab45 lab366 h 1219767446077951 39 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738631508914128733374849318795974849741634692575612330549125332430032782137966372957639 [3510727510783990,3693271757028932,3907424950185926,4162175277429911,4470275547366384,4850444681034108,5331318694386110,5959020811240714,6812915241618013,8042134428584183]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1365 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 lab280) : False:=by
  exact _c.finish FermatRank60Midwindow.lab279 lab280 h 980756872896511 40 26612728527165821691075456923923812319856186356293109052028418060172274390385075554190949875712 13306364263583077097455998994405178913941441072327031923998610243497068534868385360752220588377 [3201494311044369,3398827613898452,3634650936354722,3921442484450023,4277727762981660,4732247976771906,5332127704777694,6160370416130697,7378031828956604,9344162313332044,13055065104858532]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1363 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank62Midwindow.lab1656) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1364 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1365 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank60Midwindow.lab1094) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1362 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1363 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1349 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank60Midwindow.lab1099) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163569995743∈X
  · exact n1350 _c _card _cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1361 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab994 FermatRank62Midwindow.lab994) : False:=by
  exact _c.finish FermatRank62Midwindow.lab994 FermatRank62Midwindow.lab994 h 3000000000000001 37 2230726292678521737893007598658393751978140757982313514593883119446862113316666322036176254471079054407342338120261566464 1115363146339265378555464238654476431364824597045461735841287378690626552253835354863942953449961246145091530535319414873 [9151222817007276,9703916841937525,10365736209091932,11172539955120954,12177830966653087,13465129768293112,15172460621016247,17545478975533456]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1371 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab451) : False:=by
  exact _c.finish FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab451 h 3000000000000001 38 1828812778904055227714184040904152542550787389176964914697977888496890858122275781627827287285732875436032 914406389452032060618945955618796679361767273376250291495593244598080184576569201532875478643715229722023 [7814100224060218,8168364412797644,8578910094588976,9060306628994384,9632626952263315,10324317308247135,11177071678568575,12254560019053768,13659104489059643]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab994) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1370 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1371 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab260 FermatRank62Midwindow.lab1223) : False:=by
  exact _c.finish FermatRank64Midwindow.lab260 FermatRank62Midwindow.lab1223 h 1219767446077951 38 1744091776756339290346321144966270964194095029046025194833734405991450174448276311519458091054661632 872045888378175931704787831586641482853942489609960420649014861459615643322059287433545542178826791 [5271228353434463,5791097136501466,6464020713041788,7369257766749713,8652209068633220,10611601692224008,13973948849606984,21086325898531085,46131230949697385]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1374 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank64Midwindow.lab382) : False:=by
  exact _c.finish FermatRank62Midwindow.lab276 FermatRank64Midwindow.lab382 h 1219767446077951 39 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738626922013666508670045522827857349350932439237759831214227988168283669607625197200807 [4634182189697110,5002701480368798,5460394197834074,6044082356629144,6814096787007417,7876601734993055,9437324030611014,11954012006434925,16692718696382759,28922109818225958]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1223) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1373 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1374 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1369 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1372 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1377 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab747) : False:=by
  exact _c.finish FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab747 h 1219767446077951 38 457203194726013806928546010226038135637696847294241228674494472124222714530568945406956821821433218859008 228601597363008630800467921205380882406797395938214697776307605832023525978224983576295277298770471394471 [5029050352422160,5492653840674179,6084738374155571,6867305366631212,7949897103043451,9545969095507648,12134412413577551,17058276090585056,30076053510773940]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1379 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab114 lab286) : False:=by
  exact _c.finish lab114 lab286 h 1219767446077951 38 29261004462464883643426944654466440680812598226831438635167646215950253729956412506045236596571726006976512 14630502231232557722135278998557196540804797009820478681591210028975983229953827545398169194880205258707503 [4796868519721260,5209795360782489,5730496656431616,6407499084295560,7323606859690829,8632658154034024,10656491936610553,14200407335029194,22006920131336155]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 lab433) : False:=by
  exact _c.finish FermatRank62Midwindow.lab405 lab433 h 1219767446077951 39 3571899958796982866629265704890922934669506619486259599019488063470489957270069885991850170479947022336 1785949979398507402306892948680329931808194691961886084926649635133924956013656330102435844474694303353 [4361705990088697,4678865401209655,5067244604980164,5553866870479822,6181406394707233,7021437212788566,8203883783641904,9991704822729111,13009750044317973,19193859805904031]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank64Midwindow.lab856) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1379 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1380 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1376 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank62Midwindow.lab1921) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1377 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1378 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab49 lab387) : False:=by
  exact _c.finish lab49 lab387 h 828652498124287 39 851607312869306294114414621565561994235397963401379489664909377925512780492322417734110396022784 425803656434657877232951924290982524827165737697127557582761535059434645961336524986393185590439 [3510724230460600,3837592862979258,4255190913213858,4807381858085219,5571735627915792,6699604282097836,8531214144260061,12023884026647355,21311830173559599,121059174226710420]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 lab440) : False:=by
  exact _c.finish FermatRank60Midwindow.lab331 lab440 h 828652498124287 40 6653182131791455422768864230980953079964046589073277263007104515043068597596268888547737468928 3326591065895769274398528974751843175759508047275315126091514858036516601713071628745926278777 [3201491651345031,3455180885467067,3769609784045499,4169558819401508,4695410028311360,5417718843111145,6471869625238558,8154739171194631,11267811420660979,18981493996121522,70357928544312008]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1928) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1382 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1383 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1375 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1930) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1376 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1381 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1367 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank60Midwindow.lab1442) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1368 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1375 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1386 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab959) : False:=by
  exact _c.finish FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab959 h 1219767446077951 39 57150399340751725866068251278254766954712105911780153584311809015527839316321118175869602727679152357376 28575199670376139829789258529086227788427291036359125753024439837080830413755010702159988930706109631687 [4024723173840820,4283968950660398,4596016008139529,4978824622030490,5459542288654362,6081239542259220,6916590298662337,8098582811402443,9899471803083932,12977733061206080]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1387 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank62Midwindow.lab1205) : False:=by
  exact _c.finish FermatRank60Midwindow.lab361 FermatRank62Midwindow.lab1205 h 828652498124287 40 106450914108663286764301827695695249279424745425172436208113672240689097561540302216763799502848 53225457054332348237718707666568651999209845124896559395789089794279613801872174841346103184583 [3020502893716326,3240265856608321,3509008148771681,3845157594573289,4277711912675936,4855085737154001,5664630196429093,6881625628624048,8917126249889989,13015248467023038,25530977785083179]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1385 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank60Midwindow.lab859) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1386 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1387 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab51 lab369) : False:=by
  exact _c.finish lab51 lab369 h 1219767446077951 39 14287599835187931466517062819563691738678026477945038396077952253881959829080279543967400681919788089344 7143799917594054196376421891760728767411219623663886778378778874025232749740783188918371956393526240199 [3149427732482673,3286238179129772,3443928342412045,3627673032851405,3844511080584359,4104267694821410,4421084663353524,4816083386094528,5322276893939852,5994309699747695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1391 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 lab437) : False:=by
  exact _c.finish FermatRank60Midwindow.lab403 lab437 h 980756872896511 40 111621873712405714582164553277841341708422081858945612469359001983452811164689683937245317827498344448 55810936856203625727260712100481784198778698461376645833673349212976342117598867454252565680423834457 [2905169663918472,3059078252002595,3239745153844735,3454812975150674,3715141038892250,4036696768898536,4443959452584248,4976464195024142,5702480050835768,6750911050901834,8397828372595585]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1389 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 FermatRank60Midwindow.lab1415) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1390 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1391 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1392 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1420) : False:=by
  exact _c.finish FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1420 h 721835618979967 41 207911941618482981961527007218154783748876455908539914468972016095095893674883402767116795904 103955970809243291631187681382240381924194553389094313702783054368597842929389758925616583513 [2367030682885164,2510052364396388,2680308187614609,2886395587408033,3140956367493416,3463371826421786,3884944499930909,4459729511867061,5289797731520336,6593768672110870,8939617561708741,14406779929719867]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1388 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1424) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1389 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1392 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n1388
