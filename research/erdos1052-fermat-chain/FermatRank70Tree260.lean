import BinaryChildSieveSets27
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank64Clash00
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets09
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Links0425
import FermatRank70Tree258
import FermatRank70Tree259

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8363 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab124 FermatRank66Midwindow.lab124) : False:=by
  exact _c.finish FermatRank66Midwindow.lab124 FermatRank66Midwindow.lab124 h 3000000000000001 38 1411397739540699960607668444378576534631420162103020497374189186376165341555653133918923082767480306035964510208 705698869770352065160351093265850466147925830408920174765475325809004331698610509328116435253350870278046989639 [12862543217851409,14116849905143269,15736686805319003,17909091461651012,20974948588164450,25628122093668386,33531917012306053,49920985773787730,104294139509513305]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab124 FermatRank68Midwindow.lab428) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8362 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8363 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8357 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab124 FermatRank64Midwindow.lab794) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8358 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8361 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8365 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab227 FermatRank66Midwindow.lab227) : False:=by
  exact _c.finish FermatRank66Midwindow.lab227 FermatRank66Midwindow.lab227 h 3000000000000001 38 205227973003358135294365047185866633336436357558834047966482532501004456210071030941859132389185900318226509044071268352 102613986501679391300673649258904620169637168272956792970913092026390832094558473999798568993983601356443818931034057167 [12047858570911601,13117059461682214,14472822476222116,16248179408781733,18673580875925405,22186054868911244,27727533897402489,37770140726765422,61548457847624025]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8366 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab71 FermatRank66Midwindow.lab71) : False:=by
  exact _c.finish FermatRank66Midwindow.lab71 FermatRank66Midwindow.lab71 h 3000000000000001 39 168251721804225440097769313380548540905883331549527704402707718178768794722038881053796182008681333784576 84125860902113054357980492093445886922334675868594940885379431407972352163328370362423132905829621332017 [9813997333766120,10437889913043508,11187545129922510,12105251550063319,13254650888627335,14736162690915067,16718037521468343,19505266448642446,23713917226809579,30803481233011622]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8364 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab71 FermatRank66Midwindow.lab227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8365 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8366 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8356 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab71 FermatRank64Midwindow.lab794) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8357 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8364 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab398 FermatRank66Midwindow.lab398) : False:=by
  exact _c.finish FermatRank66Midwindow.lab398 FermatRank66Midwindow.lab398 h 3000000000000001 37 6724910219374039377325753866186477841168346564487874083765699624992914021091607541902840050128843581627646248356127321358336 3362455109687029341804702419368570732503721525248873190926067963871111372946563750014769139629627058637672893037946421823849 [12888118843333466,14187036459502595,15878816445284996,18173448924460350,21463025979683506,26573780058913950,35596948063370767,55811062611098736]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8371 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab300 FermatRank68Midwindow.lab300) : False:=by
  exact _c.finish FermatRank68Midwindow.lab300 FermatRank68Midwindow.lab300 h 3000000000000001 38 3362455109687019688662876933093238920584173282243937041882849812496457010545803770951420025064421790813823124178063660679168 1681227554843515527993196553664779836475639939031535641546603676289363066994473764192712114001044850427583343165801854026531 [11240402719804908,12141782713455721,13264577989023698,14701794316028026,16607007956316850,19253263626531838,23177290911205135,29599119309250450,42017093592537680]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab300 FermatRank66Midwindow.lab398) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8370 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8371 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab424 FermatRank68Midwindow.lab424) : False:=by
  exact _c.finish FermatRank68Midwindow.lab424 FermatRank68Midwindow.lab424 h 3000000000000001 38 5513272420080859221123704860853814588403985008214923817867926509281895865451770054370793292060469945452986368 2756636210040439784450387846906744344650671958365257651825820054434898301002295311751859311207800403512091799 [10296178852056644,11020576097652815,11904671702339756,13007817870955846,14422936733648736,16304163252067379,18927188281187533,22838514268460131,29296219467561984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8374 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab128 FermatRank68Midwindow.lab128) : False:=by
  exact _c.finish FermatRank68Midwindow.lab128 FermatRank68Midwindow.lab128 h 3000000000000001 39 2756636210040429610561852430426907294201992504107461908933963254640947932725885027185396646030234972726493184 1378318105020220594892614750166324429095662865771464133251554473473192810748914602039660822246154001451087581 [9284630643232486,9826340471644153,10470245523587542,11248276914998070,12207214904453537,13418456176007372,14996658492024611,17138356515230729,20210929996967211,24989791731797910]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab128 FermatRank68Midwindow.lab424) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8373 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8374 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab128 FermatRank66Midwindow.lab398) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8369 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8372 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8376 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab148 FermatRank68Midwindow.lab148) : False:=by
  exact _c.finish FermatRank68Midwindow.lab148 FermatRank68Midwindow.lab148 h 3000000000000001 39 400835884772183857996806732784895768235227260857097749934536196291024328535294982308318617947628711559036150476701696 200417942386092810890065102771016213527107035141674725259988673328993061546904747791691685005844532566675798470909493 [8863106538129537,9343657959834367,9910016090028947,10587416243693340,11412064670914020,12437827507788423,13748493242257299,15481900572236260,17881901876107908,21424546268402311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8377 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank62Midwindow.lab11) : False:=by
  exact _c.finish FermatRank62Midwindow.lab11 FermatRank62Midwindow.lab11 h 3000000000000001 40 328616644148877812690955690196383868956803381932671297661538512067907802191482189558195667985705730048 164308322074439764049942064713505380467929439419404834261994763134083763509326993747606653634388637643 [7662701031826207,7980751085867419,8345366830636308,8767582550930064,9262217788913892,9849652747484579,10558706397331273,11431508590395620,12532188313542366,13963388875433245,15900289510241577]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8375 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank68Midwindow.lab148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8376 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8377 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8367 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank66Midwindow.lab398) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8368 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8375 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8355 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank64Midwindow.lab794) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:802455168387583∈X
  · exact n8356 _c _card _cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8367 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8331 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank64Midwindow.lab797) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8332 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8355 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8323 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatRank64Midwindow.lab799) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245193896886271∈X
  · exact n8324 _c _card _cover (admitChoice h (req 245193896886271 hp) (FermatRank60Midwindow.kill245193896886271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8331 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8321 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab11 FermatWindowSuccessorSieve.s1106) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8322 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8323 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab163 FermatRank64Midwindow.lab534) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab212 FermatRank64Midwindow.lab523) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8385 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab385 FermatRank64Midwindow.lab385) : False:=by
  exact _c.completeState row8385 (by simpa only [same8385] using h) (close8385)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8386 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab53 FermatRank64Midwindow.lab53) : False:=by
  exact _c.completeState row8386 (by simpa only [same8386] using h) (close8386)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8384 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab53 FermatRank64Midwindow.lab385) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8385 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8386 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab53 FermatRank64Midwindow.lab523) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:802455168387583∈X
  · exact n8383 _c _card _cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8384 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab53 FermatRank64Midwindow.lab534) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8381 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8382 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8392 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab798 FermatRank64Midwindow.lab798) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8393 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab293 FermatRank66Midwindow.lab293) : False:=by
  exact _c.completeState row8393 (by simpa only [same8393] using h) (close8393)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8391 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab293 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8392 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8393 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8391
