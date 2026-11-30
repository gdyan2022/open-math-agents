import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets17
import FermatRank62Sets06
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank64Tree010

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n384 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab765) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n385 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n392 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769) : False:=by
  exact c.finish FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769 h 3000000000000001 34 122231640866240738800238225175800964257634819532677582212082091786838595878659902471204074907281722040222439203022024058937066651648 61115820433120557499487750868179912764929637746513342242588475319756940297665502000056005140587291402637227752690380856938638373887 [11047022165832064,12024402284127578,13272028587227378,14919967666722921,17197701510591882]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n404 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab235 lab235) : False:=by
  exact c.finish lab235 lab235 h 3000000000000001 35 100208971193045964499201683196223942058806815214274437483634049072756082133823745577079654486907177889759037619175424 50104485596523177535886764972804499283656529248652396098728783741835435798477350037532397981222728457374271363124737 [8979929069706415,9539180259250132,10213827308839558,11043695115221680,12089316350429403,13447401782575596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab235 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n403 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n404 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n405 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 lab480) : False:=by
  exact c.finish FermatRank62Midwindow.lab509 lab480 h 1219767446077951 36 8115458807371316259720808116888421464196279922814030216900966663250927131147658452463837974137423225056919552 4057729403685678841996031820027392676708740087885179081756068753056564070471601177337614210262468214823797817 [7052785920196849,8168909709756173,9813233680548327,12476933310087388,17533744233587313,30838901247392491,161816246345810241]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n402 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n405 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n407 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab228 FermatRank62Midwindow.lab1137) : False:=by
  exact c.finish lab228 FermatRank62Midwindow.lab1137 h 1219767446077951 36 782882587445671597650013149970499547334428243861519042840891008380906891670498012320934800678962327263742481399808 391441293722837966328498454765271654181272124253149702731643242048136993630639238268409957292002097166278459382911 [6501436619048256,7419326532179086,8723359667714032,10722109749188743,14172309949114290,21556284742105420,48522703920274344]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n408 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 lab368) : False:=by
  exact c.finish FermatRank60Midwindow.lab360 lab368 h 1219767446077951 37 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294417931872524341151955249992696423216316133183693311523866752157239095394354975934411408110151 [5486339763530301,6076775693597601,6856875200190918,7935512289476787,9524609160531252,12098844421901344,16985814726284500,29844097981337335]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n406 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n407 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n408 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n400 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n401 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n406 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n412 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab237 FermatRank60Midwindow.lab771) : False:=by
  exact c.finish lab237 FermatRank60Midwindow.lab771 h 1219767446077951 35 1603343539088735431987226931139583072940909043428390999738144785164097314141179929233274471790514846236144601906806784 801671769544371995703620272563769353472598125103194999900669362415673028587538767875852343956461516559843239780971377 [6556171303528790,7524365864171982,8921752637717670,11114984357975521,15054624010167408,24206440387572217]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n413 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 lab491) : False:=by
  exact c.finish FermatRank62Midwindow.lab513 lab491 h 1219767446077951 36 129847340917941060155532929870214743427140478765024483470415466612014834098362535239421407586198771600910712832 64923670458970955020500187983738519970025917523138353895248596110633559926647037319548570671496650447908502057 [5500157906091484,6113069188481905,6930840660603485,8076790375194390,9798058916708503,12673107475101238,18446824156284076]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n411 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n412 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n413 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n415 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab229 FermatRank62Midwindow.lab1148) : False:=by
  exact c.finish lab229 FermatRank62Midwindow.lab1148 h 1219767446077951 36 12526121399130745562400210399527992757350851901784304685454256134094510266727968197134956810863397236219879702396928 6263060699565416485704663034063029129198463466447717634018186728441937976046446078952328761142143728490384902786831 [5158969023112700,5683377397077459,6368852123427556,7303060985813425,8651396497179965,10767641096787496,14568990977578923]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n416 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 lab433) : False:=by
  exact c.finish FermatRank60Midwindow.lab484 lab433 h 1219767446077951 37 1014432350921414532465101014611052683024534990351753777112620832906365891393457306557979746767177903132114944 507216175460711417758114130579162726829728756240289309552271026852980388580111427029123064658808921305846871 [4520506547397311,4887920635140729,5347375742033105,5938410068810636,6726992405879380,7832039151702990,9491869575560360,12264297556547857]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n414 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n415 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n416 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n410 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n411 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n414 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n418 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab156 FermatRank60Midwindow.lab904) : False:=by
  exact c.finish lab156 FermatRank60Midwindow.lab904 h 828648012613111 37 253608087730353633116275253652763170756133747587938444278155208226591472848364326639494936691794475783028736 126804043865177997862145311876821075788206535324520701374041870940831903110890599936259412437432983229589727 [3971669944814461,4439404596085307,5070692302430947,5969493572178858,7351564360565330,9749987434147086,14937811705512291,34542891345105728]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n419 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 lab671) : False:=by
  exact c.finish FermatRank60Midwindow.lab75 lab671 h 828648012613111 38 1981313185393387758720900419162212271532294903030769095923087564270245881627846301871054192904644342054912 990656592696704732634839178644129171737144549740383215681745804817631614358390397761984554623095469726881 [3468533934858954,3795318528611209,4214436449397930,4771459143459811,5547852623171332,6704983517685013,8613896668139686,12359745284634686,23052854247773396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n417 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n418 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n419 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n409 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab905) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n410 c card cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n417 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab906) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n400 c card cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n409 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n383 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab907) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n384 c card cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n399 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n421 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab762) : False:=by
  exact c.finish FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab762 h 609883723038847 38 118095468604170546455436969945562617274063521804259365554039929167642943956127542368832480484524032 59047734302086162983690959965536878083263765400787660563629926642962491041202398512932143697590719 [2521830673682090,2755280109228011,3053666952743287,3448463377612556,3995397646143631,4803399439271254,6117988099715187,8633123569911118,15375437224110784]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n423 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab357 FermatRank60Midwindow.lab766) : False:=by
  exact c.finish FermatRank60Midwindow.lab357 FermatRank60Midwindow.lab766 h 609883723038847 38 1889527497666728743286991519129001876385016348868149848864638866682287103298040677901319687752384512 944763748833379864098750241453978563994408881717978901854334400848560286002851913516859739985359929 [2317322972114600,2507017053944854,2744128640976892,3048976575333693,3455423303080526,4024415729757461,4877832207249425,6300000602211288,9143616108472866]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n425 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab111 lab558) : False:=by
  exact c.finish lab111 lab558 h 609883723038847 38 30232439962667659892591864306064030022160261581890397581834221866916593652768650846421115004038152192 15116219981334099606552298108261969138078421315624057869027311024763166532056595008330324052084320809 [2130148383865499,2284024490677411,2472558171541771,2708944274674049,3014049298301732,3422935128074861,3999404097171870,4873037585664070,6353403814464390]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n426 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 lab868) : False:=by
  exact c.finish FermatRank56Midwindow.set340 lab868 h 609883723038847 39 59047734302085273227718484972781308637031760902129682777019964583821471978063771184416240242262016 29523867151043245096237478441186472938470518135546667310199105396465798138238794714952770280421599 [1892299366546633,2003142829227381,2134960284667815,2294326920125393,2490886994702608,2739381071800989,3063524715295126,3504065606941870,4137419838724207,5125633126251307]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n424 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1360) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n425 c card cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n426 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n422 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1362) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n423 c card cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n424 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n420 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1364) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n421 c card cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n422 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n382 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank58Midwindow.lab102) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n383 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n420 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n311 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n382 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n310
