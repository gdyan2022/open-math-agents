import BinaryChildSieveSets11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets05
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Tree071

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2351 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab469 FermatRank64Midwindow.lab857) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2352 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2355 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2343 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab469 FermatRank64Midwindow.lab862) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2344 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2351 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2327 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab469 FermatRank62Midwindow.lab1939) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2328 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2343 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2362 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab755 FermatRank64Midwindow.lab755) : False:=by
  exact _c.finish FermatRank64Midwindow.lab755 FermatRank64Midwindow.lab755 h 3000000000000001 39 26899640877496157509303015464745911364673386257951496335062798499971656084366430167611360200515374326510584993424509285433344 13449820438748130745861082905365420680743474049069852461010146256420485506778545676879108602268946227581348729226809278711347 [10089070852501545,10758058940806497,11566467369543750,12562949770207642,13821778048416867,15462259855068834,17688972731297703,20884515166594335,25856984279618234,34659280048680064]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2363 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab256 FermatRank66Midwindow.lab256) : False:=by
  exact _c.finish FermatRank66Midwindow.lab256 FermatRank66Midwindow.lab256 h 3000000000000001 40 13449820438748078754651507732372955682336693128975748167531399249985828042183215083805680100257687163255292496712254642716672 6724910219374070031131136262001406597979402188578255804592458680855844315211743341949228236286293701016385326613941739332753 [8775302296707502,9230956702203601,9764669257973524,10398377209715646,11163087706749656,12104105567298349,13290348033182990,14832032660631863,16917066913111311,19894143546633193,24491511433685259]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab256 FermatRank64Midwindow.lab755) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2362 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2363 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2365 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab351 FermatRank66Midwindow.lab351) : False:=by
  exact _c.finish FermatRank66Midwindow.lab351 FermatRank66Midwindow.lab351 h 3000000000000001 40 22053089680323436884494819443415258353615940032859695271471706037127583461807080217483173168241879781811945472 11026544840161770105992509627800969007617506717716632843189862446665913511515777125226657557132741386791605197 [8537162622522936,8961265030895554,9455721726233027,10039622721994870,10739651368276561,11594276696857614,12661068093668841,14030229761280447,15851544064422544,18393287565966815,22188296829198898]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2366 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab272 FermatRank64Midwindow.lab272) : False:=by
  exact _c.finish FermatRank64Midwindow.lab272 FermatRank64Midwindow.lab272 h 3000000000000001 41 11026544840161718442247409721707629176807970016429847635735853018563791730903540108741586584120939890905972736 5513272420080888871921419432230248282767846638110900519397101432782721487243968814115304421116016246006593903 [7623544276929551,7929046766935996,8277778005530648,8679611907476444,9147677284321335,9699819506959792,10360927549903000,11166789601064210,12170792661076181,13456256613084892,15160832470983770,17529413092449906]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2364 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab272 FermatRank66Midwindow.lab351) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2365 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2366 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2360 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab272 FermatRank64Midwindow.lab755) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2361 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2364 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab728 FermatRank64Midwindow.lab728) : False:=by
  exact _c.finish FermatRank64Midwindow.lab728 FermatRank64Midwindow.lab728 h 3000000000000001 40 52538361088859682635357452079581858134127707535061516279419528320257140789778183921115937891631590481465986315282244698112 26269180544429974564091628132203354434928919707975903114092044770674834946707701217123688211494103938297602517220986628019 [7885895003787366,8229559656871807,8625227570319904,9085668592493638,9628206302661765,10276946508568540,11066456424663443,12048130348445244,13301847540319817,14958880996197367,17251153069603764]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab230 FermatRank68Midwindow.lab230) : False:=by
  exact _c.finish FermatRank68Midwindow.lab230 FermatRank68Midwindow.lab230 h 3000000000000001 41 26269180544429841317678726039790929067063853767530758139709764160128570394889091960557968945815795240732993157641122349056 13134590272214996380093850803063235174161734475682816386601698645944172268835975592067303162045520519682337957404375057681 [7111849966084478,7364186896420184,7649519661111918,7974772846577380,8348954392610453,8784002823026469,9296084529318573,9907647114824389,10650798178547849,11573128042593415,12748321511949201,14296883974162160]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab230 FermatRank64Midwindow.lab728) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2369 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2370 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab352 FermatRank68Midwindow.lab352) : False:=by
  exact _c.finish FermatRank68Midwindow.lab352 FermatRank68Midwindow.lab352 h 3000000000000001 41 43072440781881712665028944225420426471906132876679092327093175853764811448841953549771822594222421448851456 21536220390940983227713873213681282574620580626646478179303963117999061370011801728532028928203830545019469 [6958380145158740,7195742514311446,7463387401678973,7767504796879615,8116095087525644,8519683134096241,8992399273174330,9553667823379923,10230942561437939,11064333837022114,12114852256160600,13480060721499996]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab177 FermatRank64Midwindow.lab177) : False:=by
  exact _c.finish FermatRank64Midwindow.lab177 FermatRank64Midwindow.lab177 h 3000000000000001 42 21536220390940856332514472112710213235953066438339546163546587926882405724420976774885911297111210724425728 10768110195470499072695148752024962333510773689580266160608148676939363465615785314669799017559364358101231 [6378273137435162,6558403865928803,6758825798001706,6983172189256979,7235998759614834,7523096296370586,7851939620604680,8232347756313771,8677481076314858,9205394758554246,9841547768320907,10623031388640893,11606069525188202]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2371 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab177 FermatRank68Midwindow.lab352) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2372 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2373 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2367 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab177 FermatRank64Midwindow.lab728) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2368 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2371 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2359 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab177 FermatRank64Midwindow.lab755) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2360 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2367 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2377 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab652 FermatRank64Midwindow.lab652) : False:=by
  exact _c.finish FermatRank64Midwindow.lab652 FermatRank64Midwindow.lab652 h 3000000000000001 40 860788508079877040297696494871869163669548360254447882722009551999092994699725765363563526416491978448338719789584297133867008 430394254039940639403182345334988013655190865784865241932809837626208109396343550370547965441489476858688341776341317801229129 [8123503576047112,8495528093727641,8925809099569148,9429192854704270,10026038553098433,10745039115784654,11627971403609991,12738113626934486,14176120643792653,16112401785954932,18860208855776825]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab117 FermatRank66Midwindow.lab117) : False:=by
  exact _c.finish FermatRank66Midwindow.lab117 FermatRank66Midwindow.lab117 h 3000000000000001 41 705698869770349980303834222189288267315710081051510248687094593188082670777826566959461541383740153017982255104 352849434885177016852807458590180164105336954379326927046048517297486213961876141516573773468398528356079121079 [7138116383721425,7393060938690126,7681481594627075,8010435144576994,8389111723035363,8829706879081899,9348759523914735,9969274488162181,10724224641705167,11662605753674145,12860515134292834,14442897455928649]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2376 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab117 FermatRank64Midwindow.lab652) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2377 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2378 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab242 FermatRank66Midwindow.lab242) : False:=by
  exact _c.finish FermatRank66Midwindow.lab242 FermatRank66Midwindow.lab242 h 3000000000000001 41 105076722177719365270714904159163716268255415070123032558839056640514281579556367842231875783263180962931972630564489396224 52538361088859994902596295942490618071833847786444648068493982704273808116067846476317000832733866214592244145429812025679 [6898170978865702,7129780163180728,7390649901259664,7686699063397549,8025558312274852,8417237166035579,8875129362571741,9417575170497382,10070377218961519,10871025680617601,11876160806359534,13175590346766382]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab247 FermatRank64Midwindow.lab247) : False:=by
  exact _c.finish FermatRank64Midwindow.lab247 FermatRank64Midwindow.lab247 h 3000000000000001 42 86144881563763425330057888450840852943812265753358184654186351707529622897683907099543645188444842897702912 43072440781882003982591786475701373755359634348563036835948764466267585548563510289994185204807088681470129 [6209864229224821,6376262079343914,6560855132613168,6766800396927421,6998030067415585,7259505016333190,7557574714555039,7900499642189254,8299228734790091,8768589987575467,9329175269358352,10010442415273221,10856062420320657]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2379 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab247 FermatRank66Midwindow.lab242) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2380 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2381 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2375 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab247 FermatRank64Midwindow.lab652) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2376 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2379 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2384 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab270 FermatRank66Midwindow.lab270) : False:=by
  exact _c.finish FermatRank66Midwindow.lab270 FermatRank66Midwindow.lab270 h 3000000000000001 41 1681227554843509844331438466546619460292086641121968520941424906248228505272901885475710012532210895406911562089031830339584 840613777421760075768954936878640706102488440289222205688834081960428298207261801193234799140124135234356376243995054553033 [6687586004976330,6899610222443617,7137503218278866,7406306890152248,7712464413440506,8064343407182262,8473012402412059,8953426254727812,9526295956309638,10221152925100307,11081604083630542,12174852258397953]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2385 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab104 FermatRank66Midwindow.lab104) : False:=by
  exact _c.finish FermatRank66Midwindow.lab104 FermatRank66Midwindow.lab104 h 3000000000000001 42 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510112192702951658660066356089878469969971709735402150759517782009577119479712900207668794392688183 [6042651901641515,6195920430755811,6365449344172321,6553971208315478,6764867201854679,7002371702372306,7271859524448980,7580257577101527,7936648708307592,8353181247879333,8846481441221623,9439926094076708,10167455684917466]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab104 FermatRank66Midwindow.lab270) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2384 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2385 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2387 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab153 FermatRank66Midwindow.lab424) : False:=by
  exact _c.finish FermatRank68Midwindow.lab153 FermatRank66Midwindow.lab424 h 2887385612654527 42 205227973003358135294365047185866633336436357558834047966482532501004456210071030941859132389185900318226509044071268352 102613986501679801376483783413955867871533466555254265982133212243419389529689262180298603708144200162104776210876082383 [5873811262097071,6025823828987878,6194141584868238,6381536591871455,6591447036518079,6828190104602565,7097262064663550,7405770295783119,7763070295984577,8181730878760939,8679043351056530,9279469437843083,10018787991731014]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2388 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s476 FermatRank68Midwindow.lab446) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s476 FermatRank68Midwindow.lab446 h 2887385612654527 43 168251721804225440097769313380548540905883331549527704402707718178768794722038881053796182008681333784576 84125860902113390549777914393700034577435472203861877363441272756398664272152767308416938472455176010033 [5395089037413918,5509007859705573,5633769343495626,5770998825554968,5922663583531836,6091167750591059,6279480703595309,6491313557546568,6731366196326396,7005680074980636,7322153690238051,7691315505798919,8127517972758429,8650847026894996]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2386 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s476 FermatRank66Midwindow.lab424) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2387 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2388 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s476 FermatRank64Midwindow.lab853) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2383 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2386 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n2382
