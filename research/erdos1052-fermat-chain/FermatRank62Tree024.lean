import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank62Tree023

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n817 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1253) : False:=by
  exact c.finish FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1253 h 1219767446077951 36 705709637880545450732000479425344622422328057584729418460176366482046111980688777447848984339388708623344467968 352854818940276404236981685137181114159495947138119485913348737352939726454428965841795221747503112857821161317 [3452899964667704,3643483889515649,3869633413656297,4142328603205306,4477587801272725,4899731894622834,5447564267660032]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n815 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1266) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n816 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n817 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n811 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n812 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n815 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n809 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n810 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n811 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n819 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab221 FermatRank60Midwindow.lab1210) : False:=by
  exact c.finish FermatRank60Midwindow.lab221 FermatRank60Midwindow.lab1210 h 1219767446077951 36 117047589777069765568392209295231921536283046229477975629113748021141585503399329069821255603948916647657472 58523794888535526014117261707364717785992983924507180960583389035807548289620755350447259015815617510138259 [3275433164236836,3441127705404174,3635875262095652,3868051391881528,4149593310517108,4498118323244994,4940758428691689]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n822 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab463 lab1002) : False:=by
  exact c.finish lab463 lab1002 h 1219767446077951 35 8043571855983715261932602886016586944844537004809307384767030445014050237722165855386469011046793373640323490081931264 4021785927991899205250569584337864532263592959778184048269218670661320153416918111006972099925157165956311904098800517 [3385807115086856,3572388872101222,3794144655135157,4062055978262184,4392206658578515,4809135595615343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n823 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab444 lab1793) : False:=by
  exact c.finish FermatRank60Midwindow.lab444 lab1793 h 1219767446077951 36 30683323374520176625160607313489276839207382870780274443318394361254139790203113719679223229041584805683520339968 15341661687260294380646845282095672091946167748290933480378450267266187848638012820332413822233058472110605207253 [2680181505123245,2775113288459511,2883244867425090,3007534991348609,3151898091356041,3321624034580582,3524040421458497]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n821 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab444 FermatRank60Midwindow.lab1279) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n822 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n823 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n825 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab456 lab996) : False:=by
  exact c.finish lab456 lab996 h 1219767446077951 36 14982320100038713332140078555823465706490980470197847829697710359495226736594300447751710211945312793627983872 7491160050019460718206506040055949735571473910301420173562112929115535644926637535950051212295539986496050053 [2591794565283590,2677855232288364,2775434766511846,2887011666036664,3015830428435601,3166222252388415,3344101585733784]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab19 lab1787) : False:=by
  exact c.finish FermatRank58Midwindow.lab19 lab1787 h 1219767446077951 37 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917908588949845141013262045511282608380747674987647316838726900579326792300435589713916593877 [2178438026838322,2227058763824988,2280874768040806,2340765732496614,2407821836827640,2483410707385267,2569271675816437,2667651266652663]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n824 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1265) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n825 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n826 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n820 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1279) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n821 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n824 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n818 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1285) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n819 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n820 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n808 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n809 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n818 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n830 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab278 FermatRank60Midwindow.lab1194) : False:=by
  exact c.finish FermatRank60Midwindow.lab278 FermatRank60Midwindow.lab1194 h 1219767446077951 35 352854818940272725366000239712672311211164028792364709230088183241023055990344388723924492169694354311672233984 176427409470137968488628077164204609821189582189666218183246075822711036258205014182459471472752498862681782911 [3845396493789718,4105306500094276,4422326594448051,4817603257511196,5324193008003270,5996821417498431]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n831 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1211) : False:=by
  exact c.finish FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1211 h 1219767446077951 36 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007585308584802952664549737318271585435479116677710451257953252215925280768282618208058443207024381 [2555639403266039,2638191099465195,2731617562086752,2838219152895460,2960994251747992,3103925746465749,3272421243082605]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n829 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1225) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n830 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n831 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n834 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab404 FermatRank60Midwindow.lab1247) : False:=by
  exact c.finish lab404 FermatRank60Midwindow.lab1247 h 1219767446077951 35 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139960506856911683742742973017478214345970833319453803358746080204453429582757831381261443237121915968137 [3032191739138650,3170761175680073,3332273448236964,3522940774716085,3751440651707111,4030273455784530]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n835 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab273 lab1781) : False:=by
  exact c.finish FermatRank60Midwindow.lab273 lab1781 h 1219767446077951 36 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030341321263461431089988028921143341297278980132500109051804550645760922903242523821510487980202633 [2384812539885860,2451719046308911,2526778404572637,2611577489767856,2708143577079548,2819108510527939,2947952224803840]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n833 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab273 FermatRank60Midwindow.lab1247) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n834 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n835 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab460 lab999) : False:=by
  exact c.finish lab460 lab999 h 1219767446077951 35 705720406155049243234605643006878822627137968596350279199593788606778809217504889031977522074135098221559545856 352860203077528911853083283855041575983923875294699787029445172694607295498966089388891212425020622800580389483 [2878654633378345,2998598837079273,3137239785435160,3299318637172581,3491327592178349,3722400508877286]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n839 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab325 lab1790) : False:=by
  exact c.finish FermatRank60Midwindow.lab325 lab1790 h 1219767446077951 36 2692068625948125651290895383550051202477752905215184854355531183174309204027896032134433686597399553769472 1346034312974083356860690437440496081244018300776118591351792267212650716943601339429576146135397089502747 [2360173749782711,2424950231541283,2497528640140127,2579408841142993,2672501474411580,2779278915766968,2902998095203225]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n837 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab325 FermatRank60Midwindow.lab1270) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n838 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n839 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n842 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab464 lab1003) : False:=by
  exact c.finish lab464 lab1003 h 1219767446077951 35 2960005922417747661095879386886323873260295290235546361447973025928566786616217626086379448745633139011080089422004224 1480002961208893711207121211000255104090058285522370004559569864170039450810106373332037280584657842916238505774237803 [2605552621236435,2695626673363437,2798224095433572,2916151778602445,3053123162758486,3214156371073740]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n843 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab344 lab1794) : False:=by
  exact c.finish lab344 lab1794 h 1219767446077951 36 11291354206088727211712007670805513958757248921355670695362821863712737791691020439165583749430219337973511487488 5645677103044456914828168356129251674446323243957540736299447253818870402686181936783148303877228725959262233627 [2178186845218309,2228209476151743,2283741293584028,2345745457951886,2415423539931531,2494294153257550,2584304907201235]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n841 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab344 lab1800) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n842 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n843 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n845 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab457 lab1289) : False:=by
  exact c.finish lab457 lab1289 h 828652498124287 36 5513440673086322212770356585991240801774515379658986556246826473490459447011756945562324391204180454855933952 2756720336543207930855294824378255199400877862416400175368634708999398901395788938761611099341766223733278827 [2119445919378767,2218167141391329,2333239520123847,2469092208354334,2631912807660199,2830616196194123,3078533216351920]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n846 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 lab1803) : False:=by
  exact c.finish FermatRank60Midwindow.lab178 lab1803 h 828652498124287 37 21031786140219731650710120183984775019357444571993631674652587368549290656467937751050263176542184013824 10515893070110076986887855645498838384121651747593673884301351476316697851333198554907262185542153430043 [1842608539741884,1907441431698686,1981131559686417,2065627063091302,2163492603967484,2278174207026356,2414413452063940,2578919475040206]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n844 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 lab1807) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n845 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n846 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n840 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1294) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n841 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n844 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n836 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n837 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n840 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n832 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1307) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n833 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n836 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n832
