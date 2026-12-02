import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets08
import FermatRank60Sets17
import FermatRank62Sets06
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets07
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Links0053
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Sets05
import FermatRank70Tree049

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1649 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab399 FermatRank60Midwindow.lab399) : False:=by
  exact _c.completeState row1649 (by simpa only [same1649] using h) (close1649)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1647 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab399 FermatRank60Midwindow.lab663) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1648 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1649 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1653 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1604 FermatRank62Midwindow.lab1604) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1604 FermatRank62Midwindow.lab1604 h 3000000000000001 40 4254772744519275165353789517704761032062798992123248128116384734052395083077747959205963620130689724745449711075328 2127386372259645246752720237451976479154238771840865144739732053075190087805448365606042439622734382705888556173837 [11103159314720355,11929360224294234,12943169171450943,14216671611922165,15864308033827963,18079338289047882,21215813009054957,25999710662828927,34191264805859470,51445602582826714,111422725878366478]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1654 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab218 FermatRank66Midwindow.lab218) : False:=by
  exact _c.finish FermatRank66Midwindow.lab218 FermatRank66Midwindow.lab218 h 3000000000000001 41 2127386372259637582676894758852380516031399496061624064058192367026197541538873979602981810065344862372724855537664 1063693186129823360173740409365181546318857828872955265291427609362354885661839557085213837979706300879050009417263 [9545413181747845,10096106415201057,10747976364159530,11531726771751418,12491882914950194,13695555196226278,15248838997949476,17329932676361818,20262926311396005,24705527329949015,32227099179463136,47725859503016200]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1652 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab218 FermatRank62Midwindow.lab1604) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1653 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1654 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1656 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab341 FermatRank66Midwindow.lab341) : False:=by
  exact _c.finish FermatRank66Midwindow.lab341 FermatRank66Midwindow.lab341 h 3000000000000001 41 3488183553512678580692642289932541928388190058092050389667468811982900348896552623038916182109323264 1744091776756347003429362085293473453827138146660774138310113621625362201120860014054244796320947187 [9270970177224032,9782167516952520,10384105490910295,11103297790770282,11977702183976796,13063641870570408,14448441286739022,16275158950207613,18795494005461969,22497082952511752,28464567103260126,39696193614947058]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1657 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab541 FermatRank62Midwindow.lab541) : False:=by
  exact _c.finish FermatRank62Midwindow.lab541 FermatRank62Midwindow.lab541 h 3000000000000001 42 1744091776756339290346321144966270964194095029046025194833734405991450174448276311519458091054661632 872045888378174105762102261947823710731957854528352791088579339691780098182359268056577360628648913 [8211007064464251,8574263551789053,8991959834843371,9477325237986644,10048253352344769,10729556338199607,11556666572993506,12581999678419679,13886515210599415,15602209005070649,17959852972338917,21402654787868325,26903775903994836]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1655 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab541 FermatRank66Midwindow.lab341) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1656 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1657 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1651 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab541 FermatRank62Midwindow.lab1604) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1652 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1655 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1660 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab638 FermatRank64Midwindow.lab638) : False:=by
  exact _c.finish FermatRank64Midwindow.lab638 FermatRank64Midwindow.lab638 h 3000000000000001 41 136152727824616805291321264566552353026009567747943940099724311489676642658487934694590835844182071191854390754410496 68076363912308719949114881305224017452565917067344559937160878933941346349114823470958875771620176480850405196765559 [8796408873047308,9242871037148642,9763849257135443,10379697588944871,11118925592422891,12022737751913631,13152984721400518,14606946535098224,16546941085603466,19265584141240081,23349357717574756,30171181854441823]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1661 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab290 FermatRank64Midwindow.lab290) : False:=by
  exact _c.finish FermatRank64Midwindow.lab290 FermatRank64Midwindow.lab290 h 3000000000000001 42 111621873712405714582164553277841341708422081858945612469359001983452811164689683937245317827498344448 55810936856203163180858483521221075286512616953121746891618622228743087088226874263821353612253264009 [7663084974684398,7965050058002108,8308831424207881,8703761353993222,9162172267114224,9700707689602988,10342386472620919,11119978672433371,12081780644580547,13302045930043029,14901130641248358,17087847963771272,20259026723487630]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1659 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab290 FermatRank64Midwindow.lab638) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1660 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1661 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1663 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab160 FermatRank64Midwindow.lab834) : False:=by
  exact _c.finish FermatRank66Midwindow.lab160 FermatRank64Midwindow.lab834 h 2887385612654527 42 16620206033278418614663240303534222781495308562981438000454627867392168293272452965648295391135506737286912933888 8310103016639256513816413989402876248455739959203130086988677929780270071719299262887492768096754061962980250609 [7393567392766568,7686136282110700,8019333751835153,8402254312457928,8846925685566905,9369595060458404,9992757270520294,10748477258081475,11684085129027000,12872487495398446,14432142497294800,16569220574629406,19677229484568021]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab343 FermatRank66Midwindow.lab412) : False:=by
  exact _c.finish FermatRank60Midwindow.lab343 FermatRank66Midwindow.lab412 h 2887385612654527 43 13625717005908900705830633945048991907766367414422071834638550046808204487877158683745766336364544 6812858502954494639507380473046856862255745444720970585590815605077953854892326485277244418476559 [6614934723516125,6824709598899290,7059503418305756,7324075867539594,7624475709424745,7968508882625808,8366426549618783,8831963912661165,9383957795856746,10048957697515556,10865623341398242,11892518333846542,13222811781965690,15014269456498714]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1662 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab343 FermatRank64Midwindow.lab834) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1663 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1664 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1658 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab343 FermatRank62Midwindow.lab1856) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1659 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1662 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1650 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab343 FermatRank60Midwindow.lab1410) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1651 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1658 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1646 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab343 FermatRank60Midwindow.lab1412) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1647 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1650 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab655 FermatRank60Midwindow.lab655) : False:=by
  exact _c.finish FermatRank60Midwindow.lab655 FermatRank60Midwindow.lab655 h 3000000000000001 42 265923296532454697834611844856547564503924937007703008007274045878274692692359247450372726258168107796590606942208 132961648266228203763059950255900713081158521202015319932803268559161148521265470495627703351502659132649347378511 [6532627904939909,6725796493357648,6941312473981478,7183291945335328,7456927969108276,7768867452320360,8127758207661530,8545063137552687,9036307195694318,9623051595604250,10336143375561618,11221317505485729,12349411175234582]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1668 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab389 FermatRank60Midwindow.lab389) : False:=by
  exact _c.finish FermatRank60Midwindow.lab389 FermatRank60Midwindow.lab389 h 3000000000000001 43 218011472094542411293290143120783870524261878630753149354216800748931271806034538939932261381832704 109005736047271995839475003424724779127445085088991502815554967617315656119361704776524540156048561 [5931775729269602,6073084635102892,6228705273080850,6400927852325973,6592558764464104,6807074692960207,7048835440905356,7323383348774370,7637873393036270,8001705727265591,8427481297701308,8932490960514630,9541121234456421,10288910225038831]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab389 FermatRank60Midwindow.lab655) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1667 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1668 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1671 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab213 FermatRank66Midwindow.lab363) : False:=by
  exact _c.finish lab213 FermatRank66Midwindow.lab363 h 1443671237959933 42 66480824133113674458652961214136891125981234251925752001818511469568673173089811862593181564542026949147651735552 33240412066557140460339810701653881221777257912399972077354851491754820403633093175220101774382927505556063751247 [4604071633252172,4863766056821445,5169960328559002,5536371637177515,5982700880789717,6538294807124744,7248872839116183,8189795713681669,9494733853672166,11425588271522689,14574766858225982,20626830093033694,37027050365052025]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1672 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab42 lab336) : False:=by
  exact _c.finish FermatRank66Midwindow.lab42 lab336 h 1443671237959933 43 54502868023635602823322535780195967631065469657688287338554200187232817951508634734983065345458176 27251434011818072350559009871997728199121952137711188585260970008167558958223274132918316408690097 [4325003431674496,4540780999549662,4791493104760345,5086370900986340,5438212017009242,5865287099582886,6394615793921024,7067915811343822,7953170286121532,9169159988788600,10943807799144043,13776919407239283,19017858026752948,32004492860109210]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1670 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab42 FermatRank66Midwindow.lab363) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1671 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1672 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1675 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab285 FermatRank68Midwindow.lab285) : False:=by
  exact _c.finish FermatRank68Midwindow.lab285 FermatRank68Midwindow.lab285 h 3000000000000001 42 4254772744519275165353789517704761032062798992123248128116384734052395083077747959205963620130689724745449711075328 2127386372259657767524107106967491638509422651307795167737858963651652302907721885448582496530743673122402012382871 [4426599156036488,4478542941241760,4534412302091231,4594669718675692,4659853288256871,4730592838512814,4807630344479226,4891846052721319,4984292264947297,5086237535651104,5199225231848888,5325152211493537,5466376174276588]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1676 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab113 FermatRank68Midwindow.lab113) : False:=by
  exact _c.finish FermatRank68Midwindow.lab113 FermatRank68Midwindow.lab113 h 3000000000000001 43 3488183553512678580692642289932541928388190058092050389667468811982900348896552623038916182109323264 1744091776756357268313399717953444887309472980390669025481949058711236413692682117837750715609090921 [4171547654568083,4210698719720313,4252556974062056,4297413265361685,4345601651936037,4397507736804862,4453579008159587,4514337773185928,4580397477146386,4652483488595817,4731459844864427,4818364051882899,4914452917691513,5021263728758402]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1674 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab113 FermatRank68Midwindow.lab285) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1675 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1676 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1678 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab142 FermatRank68Midwindow.lab455) : False:=by
  exact _c.finish lab142 FermatRank68Midwindow.lab455 h 2887385612654527 43 519381438539950581708226259485444461921728392593169937514207120856005259164764155176509230972984585540216029184 259690719269978019610750616147076173596396970926576089080255285868754419879205602767557218879727535808404986321 [4092230422898858,4133295580744334,4177258790958054,4224438056857487,4275199674144645,4329967759853546,4389236130273873,4453583232347493,4523691085318113,4600369548097686,4684587745207298,4777515242319315,4880576692656859,4995525392365803]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab472 lab472) : False:=by
  exact _c.finish lab472 lab472 h 3000000000000001 43 1785977230832503251116044513713351565318568842477958643653413308835338595044010697313292576772646240256 892988615416261431654909781262439978035372851655542061454403760254757258074047245486411263294227056527 [3915779224224361,3944447822373300,3974969376615125,4007529531356401,4042339586994588,4079641090586234,4119711448797770,4162870838966820,4209490782566304,4260004867080235,4314922271761981,4374844991711013,4440489996358717,4512718054287476]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1681 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab194 FermatRank60Midwindow.lab194) : False:=by
  exact _c.completeState row1681 (by simpa only [same1681] using h) (close1681)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab194 lab472) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887385612654527∈X
  · exact n1680 _c _card _cover (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1681 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1677 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab194 FermatRank68Midwindow.lab455) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1678 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1679 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n1677
