import BinaryChildSieveSets12
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets11
import FermatRank60Sets17
import FermatRank60Sets19
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank70NonminimalTree057
import FermatRank70NonminimalTree058
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1950 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab532 FermatRank60Midwindow.lab532) : False:=by
  exact _c.finish FermatRank60Midwindow.lab532 FermatRank60Midwindow.lab532 h 3000000000000001 43 1963762660152274233870264376468893297081185792189772310734138292239758358818888148287712160900096038486407102070784 981881330076139531340203374208929957152790694294352521166643406606558272447944164568254847346559253710851398268877 [17487081060733014,19758896409593369,22875743721090626,27416825338348224,34647424613701519]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1948 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab532 FermatRank62Midwindow.lab1446) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1949 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1950 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1944 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab532 FermatRank62Midwindow.lab1471) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1945 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1948 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1936 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab532 FermatRank62Midwindow.lab1484) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n1937 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1944 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1928 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab532 FermatRank60Midwindow.lab956) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1929 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1936 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1954 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab949 FermatRank60Midwindow.lab949) : False:=by
  exact _c.finish FermatRank60Midwindow.lab949 FermatRank60Midwindow.lab949 h 3000000000000001 41 1255844748815071833082418511168877008834653280631457271596174740502578054378469676434441845929187708442124895126150928042969401586089984 627922374407536592864324954813520421137490742025599329181882076576433169245649209010007245843138199019949167398245631896574023997016543 [38065854549555426,53781697828605613,95025973780782430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1955 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1365 FermatRank62Midwindow.lab1365) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1365 FermatRank62Midwindow.lab1365 h 3000000000000001 42 38325340234834955843579666478542389185627846698958046618535606094439027538405446668531550473913199110172268528019742677092572069888 19162670117417512918334801529647110942846316179030270445917575269283716008941179803524448145451005922677816496242237049153317373829 [22997474340989283,27462329936510884,34494033507320293,47199067923546397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1953 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1365 FermatRank60Midwindow.lab949) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1954 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1955 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1957 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1449 FermatRank62Midwindow.lab1449) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1449 FermatRank62Midwindow.lab1449 h 3000000000000001 42 1029577197565915553527373169410123128940100736615591345250179896961798430428437229489468033413989551825961406730487201792 514788598782958753270903851484900339773776251149347116309693117939611155198134858118813441031872375841446816108116572193 [22141281463747154,26221945142624483,32513914665387898,43482663572161864]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1958 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab549 FermatRank60Midwindow.lab549) : False:=by
  exact _c.finish FermatRank60Midwindow.lab549 FermatRank60Midwindow.lab549 h 3000000000000001 43 31420202562436387741924230023502292753298972675036356971746212675836133741102210372603394574401536615782513633132544 15710101281218235441711041416603188763393740393146190744076831637784324755576608415652450477713832801772892630150779 [16250232977238933,18159943112953529,20712832201422803,24299625433614839,29707889740397742]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1956 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab549 FermatRank62Midwindow.lab1449) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1957 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1958 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1952 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab549 FermatRank60Midwindow.lab949) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1953 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1956 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1962 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab952 FermatRank60Midwindow.lab952) : False:=by
  exact _c.finish FermatRank60Midwindow.lab952 FermatRank60Midwindow.lab952 h 3000000000000001 41 19622574200235497391912789237013703263041457509866519868690230320352782099663588694288153842643557944408201486346108250671396899782656 9811287100117759263886849862028411833623828393064639732790526679974650020638492922791605950915191159700298871768182692734397731776463 [38064479399108480,53778884212138093,95016965177344176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1963 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1393 FermatRank62Midwindow.lab1393) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1393 FermatRank62Midwindow.lab1393 h 3000000000000001 42 598833441169296185055932288727224831025435104671219478414618845225609805287585104195805476154893736096441695750308479329571438592 299416720584648639360632044258010142276438406793581326236618759492565010691219284108793764702891841579224446615825457583365701589 [22996984358753304,27461614191749491,34492876084633967,47196845328310048]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1961 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1393 FermatRank60Midwindow.lab952) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1962 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1963 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1965 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1453 FermatRank62Midwindow.lab1453) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1453 FermatRank62Midwindow.lab1453 h 3000000000000001 42 16087143711967430523865205772033173889689074009618614769534060890028100475444331710772938022093586747280646980163862528 8043571855983730520170860572590304300619809771941581183383958326387968781008297518003467155237804970474967682089368113 [22140827285950236,26221292592709770,32512886309619634,43480777199805646]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1966 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab561 FermatRank60Midwindow.lab561) : False:=by
  exact _c.finish FermatRank60Midwindow.lab561 FermatRank60Midwindow.lab561 h 3000000000000001 43 490940665038068558467566094117223324270296448047443077683534573059939589704722037071928040225024009621601775517696 245470332519034928786286654615465373932030864701569997714356673034814862300795024478448403967138101537415570986539 [16249994018490768,18159637584991539,20712425041359993,24299051042789964,29707009209256495]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1964 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab561 FermatRank62Midwindow.lab1453) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1965 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1966 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1960 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab561 FermatRank60Midwindow.lab952) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1961 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1964 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1969 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1458 FermatRank60Midwindow.lab1376) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1458 FermatRank60Midwindow.lab1376 h 2887385612654527 42 153301360939339823374318665914169556742511386795832186474142424377756110153621786674126201895652796440689074112078970708370288279552 76650680469670072400753168604140777911258804544909902866552745932507221256731534906520031215010591623535309723684473341387276440393 [20031464065313436,23423653850836850,28489352173192578,36872484776604213]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1970 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab713 FermatRank62Midwindow.lab1838) : False:=by
  exact _c.finish FermatRank62Midwindow.lab713 FermatRank62Midwindow.lab1838 h 2887385612654527 43 4678386259135126445749471005681443992386211755243902175114209728325076603809258626529730282460107313253450748049284994762276864 2339193129567569880003630291355986285903363866044251775768247852883556368815596454589396648417508277348739120042895239938835379 [15109412204734082,16802862348962232,19041072443443978,22137288881481591,26701868783930475]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1968 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab713 FermatRank60Midwindow.lab1376) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1969 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1970 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1972 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1438 FermatRank62Midwindow.lab1888) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1438 FermatRank62Midwindow.lab1888 h 2887385612654527 43 125680810249745550967696920094009171013195890700145427886984850703344534964408841490413578297606146463130054532530176 62840405124872958759766897891008470522631740459812399408772145232505265404265033125824352929828443288608845805263543 [14743548652770424,16341167461960950,18436397979406326,21304612796164660,25470325850338871]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1973 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank62Midwindow.lab1830) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s492 FermatRank62Midwindow.lab1830 h 2887385612654527 44 3835473945609910613027860110290807220861691000370649044402613852030778044568140914624437814258000075168763871232 1917736972804962336432538856483577156806341381153765156941178691806827043825337899447570380409767648960043914829 [12003044629531768,12954138455101795,14126818965043093,15608734553581672,17540779747764371,20164769245302289]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1971 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank62Midwindow.lab1888) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1972 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1973 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1967 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1376) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1968 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1971 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1959 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1380) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n1960 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1967 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1951 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1384) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1952 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1959 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1927 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1386) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1928 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1951 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1897 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1545) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1898 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1927 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1883 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1547) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1884 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1897 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1881 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatRank60Midwindow.lab1549) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1882 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1883 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n1881
