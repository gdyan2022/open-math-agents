import BinaryChildSieveClash01
import BinaryChildSieveSets13
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank68Sets00
import FermatRank68Sets05
import FermatRank70Links0098
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Tree094
import FermatRank70Tree095
import FermatRank70Tree104

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3078 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s524 FermatWindowSuccessorSieve.s1236) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n3079 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3116 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3076 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s524 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n3077 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3078 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3412 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1035 FermatRank62Midwindow.lab1035) : False:=by
  exact _c.completeState row3412 (by simpa only [same3412] using h) (close3412)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3413 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab135 FermatRank64Midwindow.lab135) : False:=by
  exact _c.completeState row3413 (by simpa only [same3413] using h) (close3413)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3411 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab135 FermatRank62Midwindow.lab1035) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3412 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3413 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3415 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab407 FermatRank64Midwindow.lab407) : False:=by
  exact _c.finish FermatRank64Midwindow.lab407 FermatRank64Midwindow.lab407 h 3000000000000001 40 1681201901738319745458369338596506598558099853709649953284667022535116092002455070670554517010405927054753133849074416484352 840600950869163442840752049128480193591872312275205308490819610225470857620073703490397491436094569558633208538961507134979 [9418203717214313,9964839349291816,10613257166272590,11394802787731696,12355165548765619,13563642930260169,15130650686699249,17243532152874927,20247683519930868,24857781977518891,32831340729745750]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3416 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab377 FermatRank62Midwindow.lab377) : False:=by
  exact _c.finish FermatRank62Midwindow.lab377 FermatRank62Midwindow.lab377 h 3000000000000001 41 1378297073875899071957684673394096437377525525651056835557747652899500768414205724564918706945980737389592576 689148536937953027841260876423837652586243676008430731395569993169382207862700404455040794889700380277394429 [8091696243368076,8450247000953814,8863120468944917,9343673849674491,9910034447646644,10587437778792686,11412090406253700,12437858976558010,13748532857839447,15481952376862482,17881973216579405,21424652089601396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3414 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab377 FermatRank64Midwindow.lab407) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3415 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3416 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3410 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab377 FermatRank62Midwindow.lab1035) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3411 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3414 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3419 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1009 FermatRank62Midwindow.lab1009) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1009 FermatRank62Midwindow.lab1009 h 3000000000000001 40 25051860537205930731570263782091537096472082342351227302620813586341084420717583159663595512664406404715078083411968 12525930268603040815454492541873365904515351652564167982737975041719129857050243518271065943484525796068327929644571 [6640681330877070,6853955412174217,7093771909029782,7365414494207692,7675668904276851,8033397543214984,8450399711314130,8942738064496870,9532855382684614,10253091558803857,11151815308581789]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3420 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab118 FermatRank64Midwindow.lab118) : False:=by
  exact _c.finish FermatRank64Midwindow.lab118 FermatRank64Midwindow.lab118 h 3000000000000001 41 20538226870833323478068182966025120576881252611444247298803145481638621813270534941031317516356419584 10269113435416732013727084551714889705807597266460216686435600028954034242354462372695010625058587621 [5991255641538173,6144418358871035,6314112471480431,6503167095835062,6715095953396443,6954317785465092,7226467786357311,7538847145235848,7901087852758582,8326163463278984,8831975794290993,9443940605561625]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3418 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab118 FermatRank62Midwindow.lab1009) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3419 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3420 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3422 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab360 FermatRank64Midwindow.lab360) : False:=by
  exact _c.finish FermatRank64Midwindow.lab360 FermatRank64Midwindow.lab360 h 3000000000000001 41 3131482567150741341446282972761442137059010292793903412827601698292635552589697894957949439083050800589384760426496 1565741283575382883215220196536655471431355383000336674215290366635070764559979646102000194894868460608551397764611 [5256535047298127,5357275717418068,5467431647846367,5588387473392657,5721813328755187,5869742432354655,6034675424068336,6219722876599027,6428803332756940,6666923861459101,6940586241026125,7258389691589261]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3423 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab96 FermatRank62Midwindow.lab96) : False:=by
  exact _c.finish FermatRank62Midwindow.lab96 FermatRank62Midwindow.lab96 h 3000000000000001 42 2567278358854165434758522870753140072110156576430530912350393185204827726658816867628914689544552448 1283639179427093781891026799172723651627149919553065946339585556583179816096489097691055097432689661 [4872591459905714,4947920184142463,5029563418308695,5118349877048544,5215259922805125,5321461916630762,5438359551706990,5567654246103059,5711428497403771,5872258902789178,6053371938650457,6258862643639225,6494007977014647]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3421 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab96 FermatRank64Midwindow.lab360) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3422 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3423 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3417 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab96 FermatRank62Midwindow.lab1009) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3418 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3421 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3409 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab96 FermatRank62Midwindow.lab1035) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3410 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3417 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3428 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1044 FermatRank62Midwindow.lab1044) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1044 FermatRank62Midwindow.lab1044 h 3000000000000001 39 215193843422504927418671275340352844615436781274835194020437378884494859776314249045830978177331958663008401132681525309997056 107596921711252886967018706047341567126341733878540657265819141471989633947155231176520827013912939044093887045717143011801339 [9914244004546409,10554380515054446,11325141103162292,12271050620773256,13459463657926536,14997348147254799,17065427719274472,19994991313767333,24465942762495753,32129060169221098]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3429 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab140 FermatRank64Midwindow.lab140) : False:=by
  exact _c.finish FermatRank64Midwindow.lab140 FermatRank64Midwindow.lab140 h 3000000000000001 40 176422025456115081210583638194444343984323267283335274951391699571136098357018332744309594489085534385867849728 88211012728057959921856989790062730461833094352241226913320644231121229979681799261901806059225187224722198789 [8414741515604045,8823071888688133,9298010332438612,9857302140844061,10525610387549953,11338250950704931,12347640405083880,13635072246025109,15333778989316368,17678297410480567,21123351069398623]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3427 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab140 FermatRank62Midwindow.lab1044) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3428 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3429 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3431 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab422 FermatRank64Midwindow.lab422) : False:=by
  exact _c.finish FermatRank64Midwindow.lab422 FermatRank64Midwindow.lab422 h 3000000000000001 40 26899230427813115927333909417544105576929597659354399252554672360561857472039281130728872272166494832876050141585190663749632 13449615213906634761919900192089520870168658055054755281653030502088898542525788727086901032358521540885447660305412827529699 [7005167278195297,7253469488881236,7534593739605146,7855508511850665,8225305171797244,8656073010554427,9164245995217474,9772747184019113,10514542362978621,11438816224264214,12622345735129585]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3432 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab425 FermatRank62Midwindow.lab425) : False:=by
  exact _c.finish FermatRank62Midwindow.lab425 FermatRank62Midwindow.lab425 h 3000000000000001 41 22052753182014385151322954774305542998040408410416909368923962446392012294627291593038699311135691798233481216 11026376591007264576787445195569158294890948087173094622259496342706254306048674050017318499157274235500165149 [6278810701285736,6455188545295158,6651621065933246,6871734853209448,7120087006553190,7402484027458265,7726441506719432,8101862889490382,8542069637820042,9065415071375302,9697907942277447,10477668606451950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3430 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab425 FermatRank64Midwindow.lab422) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3431 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3432 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3426 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab425 FermatRank62Midwindow.lab1044) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3427 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3430 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3435 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1022 FermatRank62Midwindow.lab1022) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1022 FermatRank62Midwindow.lab1022 h 3000000000000001 40 400829768595294891705124220513464593543553317477619636841933017381457350731481330554617528202630502475441249334591488 200414884297648946249491298451636657381509541086455381532392782460679908811803142176240624151809900669160052362393851 [5342983057318984,5452165374395128,5572020781642080,5704194721887370,5850689192572155,6013964855604344,6197080369739140,6403885799847665,6639296282525473,6909687688080787,7223482819694364]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3436 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab125 FermatRank64Midwindow.lab125) : False:=by
  exact _c.finish FermatRank64Midwindow.lab125 FermatRank64Midwindow.lab125 h 3000000000000001 41 328611629933333175649090927456401929230100041783107956780850327706217949012328559056501080261702713344 164305814966667952595141291284218121840754105738649757534158109685388955694196635979840949272674160901 [4936022533185184,5016963824962705,5104968411401803,5201003035054384,5306219294255467,5422000045348395,5550020521098733,5692329914177323,5851461892924692,6030586771797141,6233724881083531,6466051913933121]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3434 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab125 FermatRank62Midwindow.lab1022) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3435 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3436 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3437 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab224 FermatRank64Midwindow.lab369) : False:=by
  exact _c.finish FermatRank62Midwindow.lab224 FermatRank64Midwindow.lab369 h 1219767446077951 42 41076453741666646956136365932050241153762505222888494597606290963277243626541069882062635032712839168 20538226870833530557194921093914437718397935333726991989033359882392707153189288668307096367558490141 [4165584152119100,4426311635594341,4737673429518582,5116005903330432,5585519845135697,6183695043809317,6971813831838846,8057422879768224,9648148323621953,12203402527198079,16982114322395429,29121460687682305,122609804784402078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3433 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab224 FermatRank62Midwindow.lab1022) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3434 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3437 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3425 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab224 FermatRank62Midwindow.lab1044) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3426 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3433 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3442 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab227 FermatRank68Midwindow.lab401) : False:=by
  exact _c.finish lab227 FermatRank68Midwindow.lab401 h 1443671237959933 39 53798460855626231854667818835088211153859195318708798505109344721123714944078562261457744544332989665752100283170381327499264 26899230427813294183927359146156459691524076975109020039454692563347319745496469147159513558725056860290641311933454372062203 [5885167927774711,6403612699541369,7059085982266871,7914186817811752,9076493208689309,10747805969956679,13356225845490253,17996946795049121,28560875547378977,76389833132443463]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3443 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab66 lab351) : False:=by
  exact _c.finish FermatRank68Midwindow.lab66 lab351 h 1443671237959933 40 44105506364028770302645909548611085996080816820833818737847924892784024589254583186077398622271383596466962432 22052753182014549370615145116905865115632990818054930097057609707147063843852288195488850455514210762461070853 [5371537750011426,5774374173015316,6269281971070880,6891899263418041,7698981413107101,8786762172054498,10332505289504098,12702529392228637,16795878547100879,25565938680943249,57706474345886921]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3443
