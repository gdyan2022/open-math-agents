import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank62Sets06
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank66Sets01
import FermatRank70Tree011

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n434 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235) : False:=by
  exact _c.finish FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235 h 3000000000000001 41 100208971193045964499201683196223942058806815214274437483634049072756082133823745577079654486907177889759037619175424 50104485596523177535886764972804499283656529248652396098728783741835435798477350037532397981222728457374271363124737 [10519345481656087,11222565010882508,12070886819537659,13114387949325746,14429184031157674,16136882139090715,18444536437027841,21735689916420996,26809341530313778,35651382623014158,54940423294680515,129918368110230223]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n432 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n433 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n434 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480) : False:=by
  exact _c.finish FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480 h 3000000000000001 41 9898972463218132652730131634870815750681963034128975183179317425232589597225822671169350324757879878008722381810141184917504 4949486231609087532624439626661977091711078869419643428396962772518177165144021209469026548359802209355972863076195245632967 [9569294231428660,10123496102671757,10779820999031588,11569360976866709,12537255265411125,13751633395090067,15320387593955759,17425137025660974,20397178368043553,24911689970886376,32590269291021419,48553837300188148]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509) : False:=by
  exact _c.finish FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509 h 3000000000000001 42 8115458807371316259720808116888421464196279922814030216900966663250927131147658452463837974137423225056919552 4057729403685678841996031820027392676708740087885179081756068753056564070471601177337614210262468214823797817 [8228250240229658,8593527578665238,9013679799881002,9502076784639141,10076815635579396,10763012530746258,11596571112805506,12630670723023626,13947577879289995,15681683442583474,18068555303209698,21562228824787966,27164909575234324]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n435 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank64Midwindow.lab480) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n436 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n437 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n431 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n432 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n435 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137 h 3000000000000001 41 954934694267505771876861134185945033262772027599043611031891342084676530302030488056281835213138453439237806273609562960445833216 477467347133755138347335499497254718164293210746343413714292973213850192139857417800545835349295298868024169202516658702663295361 [8691211080552644,9123929485433299,9627864198663582,10222172730906847,10933560693928514,11800405441953535,12879914692961488,14261290513391361,16091731563948229,18632716124454565,22397614505399453,28551235080294996]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n441 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228) : False:=by
  exact _c.finish FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228 h 3000000000000001 42 782882587445671597650013149970499547334428243861519042840891008380906891670498012320934800678962327263742481399808 391441293722837966328498454765271654181272124253149702731643242048136993630639238268409957292002097166278459382911 [7585009388889632,7878699732345282,8212589379057527,8595538191755185,9039216075749791,9559312982383424,10177433064093087,10924171233718878,11844333241087564,13006270521001396,14519686232716156,16572479378261670,19515524406784363]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n440 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n441 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n443 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368) : False:=by
  exact _c.finish FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368 h 3000000000000001 42 77335722368891661349454153397428248052202836204132618618588417384629606228326739618510549412170936546943143607891728007168 38667861184446059750650367185387148298107018898492081714188204498342551393649747458997931676537993831512845875617940380601 [7089571642530535,7333396440300342,7608138786420209,7920077382823972,8277314467949220,8690489664716529,9173857647383337,9746966035953395,10437363454926849,11285159766332197,12351106548012110,13731836268992849,15590941003795767]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n444 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360) : False:=by
  exact _c.finish FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360 h 3000000000000001 43 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294417931872524341151955249992696423216316133183693311523866752157239095394354975934411408110151 [6376016481940620,6551557482278341,6746354773112082,6963760759445059,7207953965286855,7484210211210571,7799288115796401,8161989400336114,8583994030808311,9081141479996817,9675463311101099,10398536754807936,11297282564284370,12444572992147836]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank64Midwindow.lab368) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n443 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n444 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n439 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n442 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n430 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n431 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n438 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n449 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771) : False:=by
  exact _c.finish FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771 h 3000000000000001 40 1955706253859851820803811602812815428122157112522841315393313468589417534058558439539265198516507552643559027248352384942993066426368 977853126929930328981081214256025720284960630914055147918728875321470957920971278569342493155577165315236826425357396306559641808527 [8852195134319979,9318284170947585,9865039643075794,10515386923164099,11301847645403527,12272147645755521,13499278027976082,15100764095371919,17278743215297104,20412823481940230,25309623565775888]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237) : False:=by
  exact _c.finish FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237 h 3000000000000001 41 1603343539088735431987226931139583072940909043428390999738144785164097314141179929233274471790514846236144601906806784 801671769544371995703620272563769353472598125103194999900669362415673028587538767875852343956461516559843239780971377 [7680086384133726,7991771214518558,8347933381657677,8758824706499579,9238109891019971,9804415652673815,10483807906162554,11313917570514383,12351154769000607,13684093015469977,15460203222663589,17944569728952536]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n449 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n450 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n452 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491) : False:=by
  exact _c.finish FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491 h 3000000000000001 41 158383559411490122443682106157933052010911408546063602930869078803721433555613162738709605196126078048139558108962258958680064 79191779705745514629483636854247634189178911341188606132297689437441554149034200684574509127018104946813944994817552065845207 [7161023906507375,7418253318186554,7709381527725343,8041582218547372,8424206825170287,8869678790274692,9394867903317904,10023274955254019,10788644845610659,11741231084885862,12959297945528327,14571796413077421]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n453 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513) : False:=by
  exact _c.finish FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513 h 3000000000000001 42 129847340917941060155532929870214743427140478765024483470415466612014834098362535239421407586198771600910712832 64923670458970955020500187983738519970025917523138353895248596110633559926647037319548570671496650447908502057 [6416850890440065,6600199655229101,6804341212627109,7033025209675075,7290960540032050,7584143049541422,7920327438207640,8309723240734270,8766049689413795,9308185659418820,9962846998624068,10769124018518144,11786584419760994]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n451 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank64Midwindow.lab491) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n452 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n453 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n447 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n448 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n451 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n456 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1148 FermatRank62Midwindow.lab1148) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1148 FermatRank62Midwindow.lab1148 h 3000000000000001 41 15278955108280092350029778146975120532204352441584697776510261473354824484832487808900509363410215255027804900377753007367133331456 7639477554140093221286096119826836232114260993243388656648592380592069918001360218271192927031109677925425474208805124860762263281 [6657670665147881,6866980267502832,7101699337625353,7366753804287591,7668430826677781,8014883891795378,8416880845822781,8888943055395124,9451137076101111,10132000895162262,10973541867438284,12040246410168893]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n457 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab229 FermatRank64Midwindow.lab229) : False:=by
  exact _c.finish FermatRank64Midwindow.lab229 FermatRank64Midwindow.lab229 h 3000000000000001 42 12526121399130745562400210399527992757350851901784304685454256134094510266727968197134956810863397236219879702396928 6263060699565416485704663034063029129198463466447717634018186728441937976046446078952328761142143728490384902786831 [6018797193631484,6170233649111051,6337665999172752,6523769975529580,6731853332120770,6966054164979437,7231618908417136,7535300033188930,7885938228373928,8295337273865167,8779618978304209,9361396446768424,10073406829095784]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n455 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab229 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n456 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n457 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab433 FermatRank64Midwindow.lab433) : False:=by
  exact _c.finish FermatRank64Midwindow.lab433 FermatRank64Midwindow.lab433 h 3000000000000001 42 1237371557902266581591266454358851968835245379266121897897414678154073699653227833896168790594734984751090297726267648114688 618685778951137847475191834558718574716270235591078439691363825893166384880666756012937074046915391356466636931473535441321 [5702574074330851,5830686781079542,5971550011753080,6127166960939337,6299983633511039,6493018357027036,6710039573763456,6955814300650730,7236462352209461,7559972861412480,7936977026435391,8381938735853650,8915052826274872]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n460 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab484) : False:=by
  exact _c.finish FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab484 h 3000000000000001 43 1014432350921414532465101014611052683024534990351753777112620832906365891393457306557979746767177903132114944 507216175460711417758114130579162726829728756240289309552271026852980388580111427029123064658808921305846871 [5253561663191470,5349234923113156,5453391821623542,5567213114322832,5692109334246217,5829779544135377,5982289087254447,6152173912458295,6342582710139343,6557473874807193,6801893662730214,7082377475665589,7407542920489595,7788990824562467]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n458 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank64Midwindow.lab433) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n459 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n460 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n454 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n455 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n458 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n447 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n454 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n465 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab904 FermatRank60Midwindow.lab904) : False:=by
  exact _c.finish FermatRank60Midwindow.lab904 FermatRank60Midwindow.lab904 h 3000000000000001 40 488926563464962955200952900703203857030539278130710328848328367147354383514639609884816299629126888160889756812088096235748266606592 244463281732483010332783004150496340418152995467923126899863785083152352138825489119268096017884721523648875769621007065876845842927 [6379803718814674,6569580581026695,6781937351841364,7021158818404742,7292687086821775,7603540616523439,7962929533524352,8383183566952475,8881195059661528,9480744612074942,10216410708207858]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n466 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab137 FermatRank66Midwindow.lab137) : False:=by
  exact _c.finish FermatRank66Midwindow.lab137 FermatRank66Midwindow.lab137 h 3000000000000001 41 400835884772183857996806732784895768235227260857097749934536196291024328535294982308318617947628711559036150476701696 200417942386093349884207879928673266108655424553351563950908620430270996318806031395939424886520415805817236769525777 [5783107700652340,5920417360204513,6071979008996570,6240133023573444,6427761884377387,6638456783770868,6876749703869320,7148443082325514,7461088548756913,7824699784224238,8252844936757685,8764377326341065]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n464 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab137 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n465 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n466 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n464
