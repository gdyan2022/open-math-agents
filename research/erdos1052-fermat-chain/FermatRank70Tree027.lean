import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank68Sets02
import FermatRank68Sets05
import FermatRank70Links0030
import FermatRank70Sets05
import FermatRank70Tree024
import FermatRank70Tree025
import FermatRank70Tree026

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n914 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 lab417) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n915 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n916 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n912 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank64Midwindow.lab802) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n913 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n914 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n906 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank62Midwindow.lab1786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n907 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n912 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n894 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n895 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n906 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n886 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1290) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n887 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n894 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n870 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab80) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n871 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n886 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n856 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab82) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n857 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n870 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab83) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n839 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n856 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set717) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n829 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n838 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set725) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n827 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n828 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab52 FermatRank58Midwindow.lab52) : False:=by
  exact _c.finish FermatRank58Midwindow.lab52 FermatRank58Midwindow.lab52 h 3000000000000001 42 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907826271277453625643662206828559560512600182101169933834441136874609120336047437702811844090369515561682599 [9236538758443912,9729878295901912,10307973346743443,10994717832877030,11823918651260533,12845031370995226,14133399535900292,15809744295971436,18080382273377065,21329432778105667,26362953431875334,35207619937842960,54828781770154980]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n922 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab357 FermatRank64Midwindow.lab357) : False:=by
  exact _c.finish FermatRank64Midwindow.lab357 FermatRank64Midwindow.lab357 h 3000000000000001 43 8509805181739103259413161624904263639984505556823409573200618435351616182304385471985960788976708894408885386870784 4254902590869573217391781964929129427998668718291661450491637504994291372228323737825137820866837004612572552820139 [8475239920472072,8860256011087206,9303516059134259,9819317963049488,10427056544190792,11153716951907605,12037990532752728,13137394688489825,14541308851487532,16396583722581509,18962581858590758,22744460037534382,28874741549574162,40525789716242704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n920 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab357 FermatRank58Midwindow.lab52) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n921 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n922 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n924 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab789 FermatRank64Midwindow.lab789) : False:=by
  exact _c.finish FermatRank64Midwindow.lab789 FermatRank64Midwindow.lab789 h 3000000000000001 43 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167646783600999129480932813554028369079174553329634604978499147272643422643858303350965513049 [8011945198790373,8343841023861917,8722811069696389,9159634903182294,9668655302030365,10269383166055795,10989055750598583,11866881469542268,12961428624695681,14364257288696834,16226957490001052,18819991047833238,22677623275908590,29023280922935021]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n925 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab21) : False:=by
  exact _c.completeState row925 (by simpa only [same925] using h) (close925)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n923 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank64Midwindow.lab789) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n924 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n925 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n919 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n920 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n923 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n929 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730) : False:=by
  exact _c.finish FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730 h 3000000000000001 42 584798282391890805718683875710180499048276469405487771889276216040634575476157328316216285307513414156681343506160624345284608 292399141195946695251641722441402636653285219760321175571992190200633437920363612352625830394497917118921543326080271910822957 [9502349969337249,10032726376204586,10657309205795994,11403644523665100,12311177500715601,13438455367983514,14876283326760005,16773490203260525,19392085266369691,23240102931553925,29448956080464447,41152666497531104,71435495995207341]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n930 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479) : False:=by
  exact _c.finish FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479 h 3000000000000001 43 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600620669381064741616722290340186780575887967942473804315277374930190935510048459500003847169763492307 [8206439367795350,8560152999302655,8965430778430545,9434434669729689,9983477704483552,10634960227620916,11420501437095814,12386225809594752,13602158486260840,15180010190831964,17309619733837708,20341727986015223,25004281122753312,33095985132688112]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n928 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab730) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n929 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n930 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab200 FermatRank60Midwindow.lab1259) : False:=by
  exact _c.finish FermatRank68Midwindow.lab200 FermatRank60Midwindow.lab1259 h 1899534375366751 43 2230794369561815484835603840998903287640098224687915879157102919116814072494000825168287705065510376415922850855854800896 1115397184780916124199449871372445212925585520931330703765163521355861007138153173776554042770744675735773549699088841213 [5722181865391932,6010156046026478,6345053447820851,6739359991672268,7210422642208453,7783070122349190,8494134011141823,9400698955447921,10596242446061891,12245135168312047,14665571149024391,18564464796051510,25892055026350072,44720474719507955]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab401 lab401) : False:=by
  exact _c.finish lab401 lab401 h 3000000000000001 43 58523794888534882784196104647615960768141523114738987814556874010570792751699664534910627801974458323828736 29261897444267669868984721752761978966894351481579064703697355420420228837072395116326598119948912238377183 [5507172337847992,5618979884946904,5741225030224226,5875440910963700,6023476384661821,6187581710809159,6370523737418813,6575743167389705,6807573002141257,7071547851990154,7374851496108609,7726980585426910,8140756929019994,8633922447304453]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n936 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab425 lab425) : False:=by
  exact _c.finish lab425 lab425 h 3000000000000001 43 3657737180533430174012256540475997548008845194671186738409804625660674546981229033431914237623403645239296 1828868590266729543127020207350084529289917217994194570991490797270497903329131044505058381586652651521243 [5440003578368766,5547430161259429,5664751783614116,5793401593867883,5935103539920749,6091950068077184,6266506140952165,6461950597520020,6682271490661805,6932541082687508,7219311160751755,7551194921254470,7939746919717523,8400835841625546]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab441) : False:=by
  exact _c.completeState row937 (by simpa only [same937] using h) (close937)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n935 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 lab425) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n936 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n937 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank68Midwindow.lab436) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n934 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n935 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n932 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n928 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n931 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n940 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab720 FermatRank60Midwindow.lab720) : False:=by
  exact _c.finish FermatRank60Midwindow.lab720 FermatRank60Midwindow.lab720 h 3000000000000001 43 1089271683975850801390938229319044387057938556010812096091501817182888417460317403667077953568684708618896721873731584 544635841987929742902613610464878493177963088562145603205807381148613624553927706045564674106054487401207701748180013 [5393418698407192,5497852532149507,5611815852782261,5736675349618925,5874072174594086,6025994482186268,6194874259919177,6383718499899726,6596289812954921,6837359685346286,7113070913239984,7431468375945875,7803297020849160,8243238380343060]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n941 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab471) : False:=by
  exact _c.completeState row941 (by simpa only [same941] using h) (close941)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n939 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n940 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n941 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n944 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab407 lab407) : False:=by
  exact _c.finish lab407 lab407 h 3000000000000001 43 132965705964673488428330650389129119374757899325365774581259663052369002848506022999780637327761076475138834169856 66482852982337445002722298366225078552639630709484850807290897488393614723766086150918155671675006937396833092897 [4079351253376633,4114598051503868,4152224567047259,4192480222961895,4235650560783361,4282064024052045,4332100330195536,4386200882453125,4444881826358823,4508750569072924,4578526882604695,4655070146846440,4739414922674800,4832817986273637]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n944
