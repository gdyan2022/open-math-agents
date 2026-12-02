import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree212

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6873 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab450 FermatRank62Midwindow.lab993) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6874 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6875 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6877 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab868 FermatRank62Midwindow.lab868) : False:=by
  exact _c.finish FermatRank62Midwindow.lab868 FermatRank62Midwindow.lab868 h 3000000000000001 40 93496004756626422485663599511964372042053269592531298581834580311768029979036379340075438541381127853693564598969939278221208640845878888079818752 46748002378313525499869363925856839477461497487459689097365705364935407898411381983647952033746327471978146803886459545195169562817031616921653363 [5950288686059136,6104213401755631,6275083564005834,6465860440174954,6680237963208653,6922884263014811,7199785490441630,7518746315514446,7890137238158529,8328043423834826,8852091512387728]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6878 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab250 FermatRank62Midwindow.lab250) : False:=by
  exact _c.finish FermatRank62Midwindow.lab250 FermatRank62Midwindow.lab250 h 3000000000000001 41 76650680469669911687159332957084778371255693397916093237071212188878055076810893337063100947826398220344537056039485354185144139776 38325340234835244900628149532208432617307543684444213933890800398172526828178225822944803490535159843155414527231653817544934640013 [5436085914093759,5548729087180446,5672294401122248,5808451348650219,5959227940972175,6127112406060045,6315191586603998,6527342477428038,6768502333902219,7045057713439428,7365418384953003,7740887409547324]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6876 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab250 FermatRank62Midwindow.lab868) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6877 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6878 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6872 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab250 FermatRank62Midwindow.lab993) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6873 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6876 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6883 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab382 FermatRank66Midwindow.lab382) : False:=by
  exact _c.finish FermatRank66Midwindow.lab382 FermatRank66Midwindow.lab382 h 3000000000000001 38 25097642671023182741587761797595533664862220599362073329086918882558073293644300928742129419255617925200533297389952780441621010376603725042479111090470912 12548821335511656248935511199792317770963997651145445583755659140778571704881720817929674595968054750313654287034330805112644536395092192404056788890444761 [7350013406159744,7649803944099625,7993974443124355,8393167430203395,8861723908215578,9419442829806983,10094450628873238,10928093881682808,11983740793513066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6884 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab225 lab225) : False:=by
  exact _c.finish lab225 lab225 h 3000000000000001 39 12548821335511591370793880898797766832431110299681036664543459441279036646822150464371064709627808962600266648694976390220810505188301862521239555545235456 6274410667755832470617005357246583053025994282854161509565797374749183811318710146111301974091023672477863752457446257994098711728956219844902553423303539 [6652183012924717,6872350393322603,7120765707635394,7403238016369831,7727286409530024,8102819225239360,8543164945739461,9066687269115978,9699410841941018,10479481413010358]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6882 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab225 FermatRank66Midwindow.lab382) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6883 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6884 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6886 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab348 lab348) : False:=by
  exact _c.finish lab348 lab348 h 3000000000000001 39 20575760364586136913222344886990880912746959349865795937831726948394238842936847178701895203703811415115774281746856805056010675586498297856 10287880182293130079850958259577830808637309838306144337409917138855279184087040268699633520128106138837015892458771669234719702469069302311 [6510974244521677,6717871379535341,6950679789049033,7214592230832168,7516288329877858,7864507788150991,8270910925655580,8751409905728437,9328301126165486,10033824012833965]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6887 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab66 FermatRank66Midwindow.lab66) : False:=by
  exact _c.finish FermatRank66Midwindow.lab66 FermatRank66Midwindow.lab66 h 3000000000000001 40 10287880182293068456611172443495440456373479674932897968915863474197119421468423589350947601851905707557887140873428402528005337793249148928 5143940091146568603022087202081640350267659410800874243724043793325380216439391212330842111766460603690809093735351253445678813575757710989 [5985725108161829,6142475039369545,6316595600856228,6511143621501403,6729937866052234,6977812208713983,7260976941305304,7587546229433631,7968328252667091,8418044469551844,8957276968926701]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6885 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab66 lab348) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n6886 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6887 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6881 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab66 FermatRank66Midwindow.lab382) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6882 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6885 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6890 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab292 FermatRank68Midwindow.lab292) : False:=by
  exact _c.finish FermatRank68Midwindow.lab292 FermatRank68Midwindow.lab292 h 3000000000000001 39 803124565472741847730808377523057077275591059179586346530781404241858345396617629719748141416179773606417065516478488974131872332051319201359331554895069184 401562282736373424985380291110403292009111066108877056048141984029496718543373722874943724438475118310792463196827355892180422948448477178882540124757334427 [6261566488755155,6445987694467461,6652514571500395,6885375059798153,7149948701351160,7453187380678343,7804235068801937,8215365781187523,8703448211061817,9292317685269222]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6891 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab123 FermatRank68Midwindow.lab123) : False:=by
  exact _c.finish FermatRank68Midwindow.lab123 FermatRank68Midwindow.lab123 h 3000000000000001 40 658424331666756381223115036383708189207902699195705470010615262348615642973979109718460646518521965283704777015899417761792341618767945531392 329212165833380510998243551170801789828875213144462296387862447973354465849060517481250772813536900475047149494016710741083613350893009842277 [5675125923019565,5807920090479983,5954586791194919,6117419649692000,6299247405623117,6503599636360975,6734938134385956,6998986430563336,7303209728520757,7657531943078991,8075438765345370]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6889 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab123 FermatRank68Midwindow.lab292) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6890 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6891 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6894 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab318 FermatRank68Midwindow.lab318) : False:=by
  exact _c.finish FermatRank68Midwindow.lab318 FermatRank68Midwindow.lab318 h 3000000000000001 39 12548821335511591370793880898797766832431110299681036664543459441279036646822150464371064709627808962600266648694976390220810505188301862521239555545235456 6274410667755834765640714127876430519818614645656462572545626217251164927339746249344636046654287887796883494924083708566723001331807012020832309740991307 [6261527370699015,6445945147258739,6652468029451366,6885323817563117,7149891866732807,7453123806603148,7804163252780672,8215283712387103,8703353129818221,9292205689864950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6895 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab141 FermatRank68Midwindow.lab141) : False:=by
  exact _c.finish FermatRank68Midwindow.lab141 FermatRank68Midwindow.lab141 h 3000000000000001 40 10287880182293068456611172443495440456373479674932897968915863474197119421468423589350947601851905707557887140873428402528005337793249148928 5143940091146570484547714197674571854736713554665469416246331114812640417531676047171392018853100879145175537250596643864277832469667903157 [5675094592528021,5807886435236725,5954550483756658,6117380293721875,6299204516174143,6503552612855168,6734886222889345,6998928670006436,7303144872200746,7657458340953032,8075354181963424]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6893 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab141 FermatRank68Midwindow.lab318) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6894 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6895 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6897 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab209 FermatRank68Midwindow.lab209) : False:=by
  exact _c.finish FermatRank68Midwindow.lab209 FermatRank68Midwindow.lab209 h 3000000000000001 40 98037666683684307584327194521857553378368049216258098941745776884992473803298050502898943043967257520314583192929503048600082071783608300947184027697152 49018833341842509085277381812089307719640509354820616757357288933351404133393825159408057236757939586874507580765687256794153115560753649458209932652077 [5518692194137756,5640108407995087,5773823495331078,5921805876179142,6086467701126605,6270797353428187,6478542446446917,6714467289599975,6984722749820092,7297390243560191,7663303647192223]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6898 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab358 FermatRank62Midwindow.lab358) : False:=by
  exact _c.finish FermatRank62Midwindow.lab358 FermatRank62Midwindow.lab358 h 3000000000000001 41 80374063924164597317274784714808128565417809960413265382155183392164995480222059291804278139468013340295993288073659394750041701509758976 40187031962082622884494557395836642516919284328878737451267298758756730197118229439788225118525591189339151474588141336736849517642217427 [5081853510550475,5171574006386026,5269376058336071,5376403079642248,5494024859790325,5623896505092060,5768036806206804,5928933937184199,6109690293198687,6314224486907150,6547558672742240,6816236435893523]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6896 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab358 FermatRank68Midwindow.lab209) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6897 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6898 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6892 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab358 FermatRank68Midwindow.lab318) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6893 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6896 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6888 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab358 FermatRank66Midwindow.lab314) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n6889 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6892 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6880 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab358 FermatRank62Midwindow.lab1742) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6881 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6888 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6900 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab54 FermatRank68Midwindow.lab388) : False:=by
  exact _c.finish FermatRank68Midwindow.lab54 FermatRank68Midwindow.lab388 h 1219767446077951 41 19162670117417477921789833239271194592813923349479023309267803047219513769202723334265775236956599555086134264009871338546286034944 9581335058708837028598913381300103256508090031509699206787648690422305605146124564287978342015000991505805078510758941672193410701 [4005750327549570,4248333111712153,4537189706459499,4886956514788043,5319170104547165,5866876741093179,6583506932957485,7561458362469271,8975540761364083,11201225390332169,15218444422674536,24647267179201284]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6902 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab80 lab253) : False:=by
  exact _c.finish lab80 lab253 h 1219767446077951 41 1226410887514718586994549327313356453940091094366657491793139395022048881228974293393009615165222371525512592896631765666962306236416 613205443757365794101802944445182278191806954940758070836713647671473515930944645528872603795255291406840607274165264967740613537893 [3867551561500871,4089480364058794,4352015375192798,4667423365873097,5053465260331593,5536859951742160,6159746754234083,6992685730261141,8163477408808579,9929973322383936,12901946847296453,18952438665612009]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6904 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab107 lab275) : False:=by
  exact _c.finish lab107 lab275 h 1219767446077951 41 19162670117417477921789833239271194592813923349479023309267803047219513769202723334265775236956599555086134264009871338546286034944 9581335058708840533213495658388745449607262808490199251256185331074243541219568238340120525899646148131554110773333556510043141813 [3867537365521267,4089464095348397,4351996478189362,4667401058557449,5053438403601801,5536826815704868,6159704571639487,6992629769421652,8163398829018737,9929853422287057,12901737907887165,18951972782613569]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6905 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 lab140) : False:=by
  exact _c.finish FermatRank60Midwindow.lab187 lab140 h 1219767446077951 42 149708360292324046263983072181806207756358776167804869603654711306402451321896276048951369038723434024110423937577119832392859648 74854180146162892985688593090720786790472704916352727778381999303071546628421614432661139131678893478606867967686492943768844243 [3614257865173882,3796010015663511,4007620052805421,4257103888268904,4555628812530983,4919230964504645,5371793409225208,5950514773926461,6716691984461476,7779005976827963,9350276057521623,11911484102420000,16828387111478410]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6903 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 lab275) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6904 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6905 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6901 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 FermatRank68Midwindow.lab322) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n6902 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6903 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6899 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 FermatRank62Midwindow.lab1724) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6900 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6901 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6879 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 FermatRank62Midwindow.lab1742) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6880 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6899 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6879
