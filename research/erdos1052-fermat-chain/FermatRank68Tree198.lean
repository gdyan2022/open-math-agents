import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank62Sets00
import FermatRank62Sets13
import FermatRank62Sets16
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank68Extra0736
import FermatRank68Sets00
import FermatRank68Sets02

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab169 FermatRank62Midwindow.lab1076) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab403 FermatRank64Midwindow.lab403) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab85 FermatRank64Midwindow.lab85) : False:=by
  exact _c.completeState row6383 (by simpa only [same6383] using h) (close6383)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab85 FermatRank64Midwindow.lab403) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6382 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6383 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6379 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab85 FermatRank62Midwindow.lab1076) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6380 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6381 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6386 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab474 FermatRank64Midwindow.lab474) : False:=by
  exact _c.finish FermatRank64Midwindow.lab474 FermatRank64Midwindow.lab474 h 3000000000000001 35 634692017891569066733161635847336454948441892522127434007070180291987968356572017160493272406863565481619413320410163411922023465182807308293640133554893425112776704 317346008945785093808354881787609005493847341407373678738442769673757906813171710209628966483509906515507213779138594649981531571990729782791627167029884983547772529 [19818491103121787,23731513079507165,30017442361672455,41773958017460644,71644139118152667,301929880340930503]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6387 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab159 FermatRank64Midwindow.lab159) : False:=by
  exact _c.finish FermatRank64Midwindow.lab159 FermatRank64Midwindow.lab159 h 3000000000000001 36 520338544804062295402984030610112744224133346713671674234898416810206596519860550982910149527505715631019790124437300921492117755494397532082800689152 260169272402031820461737506766348070830465287674244160061759643938541118278474281808881475708957219212848454380112916034157997732144820416508481134479 [13921889513003366,15538135186796730,17715814356905280,20808952568640183,25548442081468550,33725373629411164,51207132165966110]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6385 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab159 FermatRank64Midwindow.lab474) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6386 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6387 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6389 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab356 FermatRank64Midwindow.lab356) : False:=by
  exact _c.finish FermatRank64Midwindow.lab356 FermatRank64Midwindow.lab356 h 3000000000000001 36 4958531389777883333852825280057316054284702285329120578180235783531156002785718884066353690678621605325151666565704401655640808321740682096044063543397604883693568 2479265694888950110522653796569399429987709082085147932948374710602091773893722766730289680728807980935409505150785583755737815966000596815944182917338300258665487 [10570562881838712,11391927690672989,12413209627999852,13717510673940531,15441399929866913,17826156266710431,21341918735671550]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab78 FermatRank62Midwindow.lab78) : False:=by
  exact _c.finish FermatRank62Midwindow.lab78 FermatRank62Midwindow.lab78 h 3000000000000001 37 4065144881281736682835812739141505814251041771200559954960143881329739035311410554553985543183638403367342110347166413449157169964799980719396880384 2032572440640876930078569090614052091045273811591851414323594188628766932427151983182752326452668137805095653569967936711360015531528927396252196337 [8756333875215193,9249316797473462,9834648553700999,10540959889624971,11410080707314266,12505637141209680,13929374562681103,15854733710625458]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6388 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab78 FermatRank64Midwindow.lab356) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6389 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6390 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6384 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab78 FermatRank64Midwindow.lab474) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6385 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6388 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab78 FermatRank62Midwindow.lab1076) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6379 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6384 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6393 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab32 FermatRank62Midwindow.lab1072) : False:=by
  exact _c.finish FermatRank66Midwindow.lab32 FermatRank62Midwindow.lab1072 h 1219767446077951 36 22623632975171007522390299188647209780441681335255799896780671522460780930576243183383350026375986696053409695028215882372656499350146827572130613297152 11311816487585567014194396742676081578263256569332371816936814019177394367610383997421038003506027094878371434548429025299762172202803804329427906310111 [6438040858140642,7334551172349676,8603007252805057,10535463353743251,13838139512427350,20768832961754308,44590252812106472]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6394 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab74 FermatRank66Midwindow.lab178) : False:=by
  exact _c.finish FermatRank64Midwindow.lab74 FermatRank66Midwindow.lab178 h 1219767446077951 37 176747132618523496268674212411306326409700635431685936693598996269224851020126899870182422081062396062917263242407936581036378901173022090407270416384 88373566309262387200713578124018615868259825881594427008612912879870446012204202807850648077622805294815043685695348047118736850205967138547897046433 [5116560773380618,5614830477959723,6259206389858572,7124992567424885,8349977627721827,10216206888477180,13405697652661996,20098870608144687]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6392 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab74 FermatRank62Midwindow.lab1072) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6393 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6394 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6396 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab19 FermatRank64Midwindow.lab473) : False:=by
  exact _c.finish lab19 FermatRank64Midwindow.lab473 h 1219767446077951 37 42139800219183801715057900526835042574334296091004833386802434031778538470298504798455815811410521522263828096963867326029867863934760592080896 21069900109592093530886278050705623729084740834434183561002094423237759019242240759063549532488320022665210475868966445474300848169611525599199 [4046155186514081,4324503404181729,4663665223511706,5086014644344367,5626435340050380,6342484276208823,7336386919203117,8808801027706659]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6397 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab52 lab169) : False:=by
  exact _c.finish FermatRank62Midwindow.lab52 lab169 h 1219767446077951 38 329217189212373450898889847865898770111986688210975260834394015873269831799207068737936061026644699392686157007530213484608342686990317125632 164608594606188500611652234840324756509075082753014244880687717495389663342288437116225227397583716612624821216560810691308692277497711662497 [3523692972548519,3713251827904468,3936799640932471,4204378309620951,4530417645696878,4936425978333984,5455937299442472,6144281642576877,7099729276647598]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6395 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab52 FermatRank64Midwindow.lab473) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6396 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6397 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6391 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab52 FermatRank62Midwindow.lab1072) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6392 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6395 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6377 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab52 FermatRank62Midwindow.lab1076) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n6378 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6391 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6401 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab22 FermatRank64Midwindow.lab479) : False:=by
  exact _c.finish lab22 FermatRank64Midwindow.lab479 h 1219767446077951 36 1984934024063347989665924189033938385864766489844023415507882754555536638335649684840813253507635939144210014817952350316971274396874990585643008 992467012031681351942674418515176957627439988477059933865074909586713491607442916164275416550916417751551203969325157579171259585166459970459889 [4856365316027663,5308561678916790,5889185032031094,6662001690283472,7741365310030718,9354792817486547,12028961143919599]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6402 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab27 lab181) : False:=by
  exact _c.finish FermatRank64Midwindow.lab27 lab181 h 1219767446077951 37 15507297062994906169265032726827643639568488201906432933655334019965129986997263162818853543028405774564140740765252736851338081225585863950336 7753648531497523275374763596104154818010747380430164195640266929035110160679146524396784919073104760984183217509944741139680240814495760263567 [4087219859492495,4372763624617994,4721466279471120,5156888488090326,5715973707559250,6460122851183523,7499447644091632,9053025307244104]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6400 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab27 FermatRank64Midwindow.lab479) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6401 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6402 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6405 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab31 FermatRank64Midwindow.lab488) : False:=by
  exact _c.finish lab31 FermatRank64Midwindow.lab488 h 1219767446077951 36 8325416716864996726447744489761803907586133547418746787758374668963305544317768815726562392440091450096316641990996814743873884087910360513324811026432 4162708358432534526106852558055697435760908966151151744935913879782746107539531508813080240895380722603660869941179216921797197551226690815311495582449 [4143958903529694,4448671990394747,4824277103969709,5298770683174079,5917125604330783,6756458084378743,7960992390865172]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6406 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab84 lab205) : False:=by
  exact _c.finish FermatRank64Midwindow.lab84 lab205 h 1219767446077951 37 65042318100507786925373003826264093028016668339208959279362302101275824564982568872863768690938214453877473765554662615186514719436799691510350086144 32521159050254229308749702714166813809395364610216532428966523353714677129572177777526660276262972484802856614945716723121674302882967482211948687247 [3582840523397674,3786614493032565,4028848933987043,4321567076383279,4682386600911547,5138201874592762,5732215429195080,6538507823591841]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6404 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab84 FermatRank64Midwindow.lab488) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6405 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6406 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6407 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab12 FermatRank64Midwindow.lab622) : False:=by
  exact _c.finish FermatRank64Midwindow.lab12 FermatRank64Midwindow.lab622 h 609883723038847 38 121150758304647704447383068178340965934128814077394007294182297030977578023416118459522293304909420113782349537228537006651078759574889562112 60575379152324692993120631883665562725578420588063399595952115078717289692101368297004904301201203220219343932410830568458207891434154356623 [2737806975520509,3022859691217568,3396095541979602,3905922323227908,4644114115293093,5808388595454918,7917301325594462,12905243195203241,39345932977796338]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6403 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab12 FermatRank64Midwindow.lab626) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6404 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6407 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6399 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab12 FermatRank62Midwindow.lab1329) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6400 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6403 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6409 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab23 FermatRank64Midwindow.lab477) : False:=by
  exact _c.finish FermatRank64Midwindow.lab23 FermatRank64Midwindow.lab477 h 609883723038847 38 1255863911485189250560340301002116280029246094554806750619484008305625273892238879157776111704424665041679981260414937914307947872124928 627931955742604428074103602580446781783723025188727282514648849760834428067178014195971720341551760856633417476756074398665844632476127 [2434144232777533,2648233215469765,2919252893731144,3273394200356403,3755823434300140,4451667887388609,5542761873146342,7499446680452772,12028958582077272]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6411 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab7 FermatRank66Midwindow.lab206) : False:=by
  exact _c.finish FermatRank66Midwindow.lab7 FermatRank66Midwindow.lab206 h 609883723038847 38 5267475027397975214382237565854380321791787011375604173350304253972317308787313099806976976426315190282978512120483415753733482991845074010112 2633737513699032079506773679001763110490420359790338023469352718186450174755613115369962528215404060729249733335529159724832030488257609482207 [2250434321819374,2426870422701549,2645830107277744,2924792962034530,3292339771083698,3798628762650929,4540495755658051,5732214866204963,7960991268767654]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n6411
