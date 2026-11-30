import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Tree023

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n817 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab456 FermatRank62Midwindow.lab996) : False:=by
  exact c.finish FermatRank62Midwindow.lab456 FermatRank62Midwindow.lab996 h 1219767446077951 38 14982320100038713332140078555823465706490980470197847829697710359495226736594300447751710211945312793627983872 7491160050019460718206506040055949735571473910301420173562112929115535644926637535950051212295539986496050053 [2735783152243789,2830875531276271,2938695635130190,3061982070038886,3204319830212826,3370494655768313,3567041691449369,3803125242492522,4092008801818090]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n818 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank62Midwindow.lab1787) : False:=by
  exact c.finish FermatRank58Midwindow.lab19 FermatRank62Midwindow.lab1787 h 1219767446077951 39 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917908588949845141013262045511282608380747674987647316838726900579326792300435589713916593877 [2296191433694448,2350784250704154,2411210469071709,2478457834408180,2553750432999012,2638623876596846,2735031138772336,2845494684429508,2973330373654416,3122986018334892]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n816 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1265) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n817 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n818 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n812 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1279) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n813 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n816 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n810 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank60Midwindow.lab1285) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n811 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n812 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n796 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n797 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n810 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n822 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab278 FermatRank60Midwindow.lab1194) : False:=by
  exact c.finish FermatRank60Midwindow.lab278 FermatRank60Midwindow.lab1194 h 1219767446077951 37 352854818940272725366000239712672311211164028792364709230088183241023055990344388723924492169694354311672233984 176427409470137968488628077164204609821189582189666218183246075822711036258205014182459471472752498862681782911 [4065133436291988,4346795117746881,4690346388050963,5118703461105646,5667689331100256,6396609511998327,7411264775798491,8920624075387220]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n823 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1211) : False:=by
  exact c.finish FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1211 h 1219767446077951 38 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007585308584802952664549737318271585435479116677710451257953252215925280768282618208058443207024381 [2697619370114153,2788944876577492,2892300948091855,3010232434889124,3146056392482242,3304179020431282,3490582659288112,3713599755790976,3985192563861093]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n821 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab224 FermatRank60Midwindow.lab1225) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n822 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n823 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab404 FermatRank60Midwindow.lab1247) : False:=by
  exact c.finish FermatRank62Midwindow.lab404 FermatRank60Midwindow.lab1247 h 1219767446077951 37 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139960506856911683742742973017478214345970833319453803358746080204453429582757831381261443237121915968137 [3205459838518001,3357276538955372,3534229414796780,3743124573135841,3993469080849505,4298958352836832,4680068099550309,5168842983392254]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n827 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab273 FermatRank62Midwindow.lab1781) : False:=by
  exact c.finish FermatRank60Midwindow.lab273 FermatRank62Midwindow.lab1781 h 1219767446077951 38 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030341321263461431089988028921143341297278980132500109051804550645760922903242523821510487980202633 [2517302125435074,2591817277526563,2675412428371027,2769854913390151,2877402550647020,3000986478949097,3144482373124096,3313124241192432,3514156651920917]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n825 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab273 FermatRank60Midwindow.lab1247) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n826 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n827 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n830 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab460 FermatRank62Midwindow.lab999) : False:=by
  exact c.finish FermatRank62Midwindow.lab460 FermatRank62Midwindow.lab999 h 1219767446077951 37 705720406155049243234605643006878822627137968596350279199593788606778809217504889031977522074135098221559545856 352860203077528911853083283855041575983923875294699787029445172694607295498966089388891212425020622800580389483 [3043149183857108,3174987003966289,3327375530006988,3505526051995868,3716574533609210,3970560542802439,4282071330489104,4673145660686308]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n831 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab325 FermatRank62Midwindow.lab1790) : False:=by
  exact c.finish FermatRank60Midwindow.lab325 FermatRank62Midwindow.lab1790 h 1219767446077951 38 2692068625948125651290895383550051202477752905215184854355531183174309204027896032134433686597399553769472 1346034312974083356860690437440496081244018300776118591351792267212650716943601339429576146135397089502747 [2491294513659528,2563518816200785,2644442089560134,2735736649697114,2839532816562304,2958587232913224,3096531301550107,3258248066412918,3450462316949319]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n829 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab325 FermatRank60Midwindow.lab1270) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n830 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n831 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n834 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab464 FermatRank62Midwindow.lab1003) : False:=by
  exact c.finish FermatRank62Midwindow.lab464 FermatRank62Midwindow.lab1003 h 1219767446077951 37 2960005922417747661095879386886323873260295290235546361447973025928566786616217626086379448745633139011080089422004224 1480002961208893711207121211000255104090058285522370004559569864170039450810106373332037280584657842916238505774237803 [2754441342449946,2854192948267169,2967813434550758,3098411264765098,3250098850678388,3428433462478656,3641112878643156,3899115779499107]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n835 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab344 FermatRank62Midwindow.lab1794) : False:=by
  exact c.finish FermatRank62Midwindow.lab344 FermatRank62Midwindow.lab1794 h 1219767446077951 38 11291354206088727211712007670805513958757248921355670695362821863712737791691020439165583749430219337973511487488 5645677103044456914828168356129251674446323243957540736299447253818870402686181936783148303877228725959262233627 [2299197225508215,2355535731931843,2418079016736030,2487911849342909,2566387511177252,2655216356693521,2756591901014651,2873374395577133,3009364985980166]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n833 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab344 FermatRank62Midwindow.lab1800) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n834 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n835 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n837 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab457 FermatRank62Midwindow.lab1289) : False:=by
  exact c.finish FermatRank62Midwindow.lab457 FermatRank62Midwindow.lab1289 h 828652498124287 38 5513440673086322212770356585991240801774515379658986556246826473490459447011756945562324391204180454855933952 2756720336543207930855294824378255199400877862416400175368634708999398901395788938761611099341766223733278827 [2237192914899810,2344919549470833,2470488903660544,2618734160375809,2796407358138962,3013236595948583,3283768764108714,3630774984905719,4092019376093032]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank62Midwindow.lab1803) : False:=by
  exact c.finish FermatRank60Midwindow.lab178 FermatRank62Midwindow.lab1803 h 828652498124287 39 21031786140219731650710120183984775019357444571993631674652587368549290656467937751050263176542184013824 10515893070110076986887855645498838384121651747593673884301351476316697851333198554907262185542153430043 [1942209001349553,2013410400126390,2094339077382784,2187134537390791,2294613367844301,2420560094965503,2570182061874517,2750847440042886,2973335776506059,3254070706473393]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n836 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank62Midwindow.lab1807) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n837 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n838 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n832 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1294) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n833 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n836 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n829 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n832 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n824 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank60Midwindow.lab1307) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n825 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n828 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n820 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab178 FermatRank58Midwindow.lab89) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n821 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n824 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n841 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab276 FermatRank60Midwindow.lab1192) : False:=by
  exact c.finish FermatRank60Midwindow.lab276 FermatRank60Midwindow.lab1192 h 1219767446077951 38 28576071722917423234470754222468730843819103083368646393826598637974019898290851823686829981432840978432 14288035861458935373878244734940728174971700832669040900077616456918182858746979997707627072965199933391 [2426499413725341,2493162062365498,2567620568063874,2651327388200142,2746119684324550,2854355722046745,2979113734283396,3124489377509594,3296053945186402]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n842 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1202) : False:=by
  exact c.finish FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1202 h 1219767446077951 39 3488290005238943265926605740047452495583386606856524217996410966549562975865582498008646237967876096 1744145002619507641049871298852306146682688157565328153115059471718513187055718686224619636733044461 [1889066084444509,1916743355876588,1946808426074112,1979584228778317,2015454679689120,2054879784286375,2098415471214470,2146739970529176,2200689403165399,2261306566149324]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n840 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab211 FermatRank60Midwindow.lab1222) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n841 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n842 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n845 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab403 FermatRank60Midwindow.lab1246) : False:=by
  exact c.finish FermatRank62Midwindow.lab403 FermatRank60Midwindow.lab1246 h 1219767446077951 38 7491045745732464996377101394894842978322114958686590440263279873353061472217557060468560358652730665450078208 3745522872866300297521542550016791708506207566280692314251565361874117417749028063719880563233879729980058297 [2099281259684710,2141004838343340,2186884247288512,2237572934735205,2293868920771890,2356757120479277,2427467459710078,2507556114564590,2599021371093917]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n846 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab272 FermatRank62Midwindow.lab1780) : False:=by
  exact c.finish FermatRank60Midwindow.lab272 FermatRank62Midwindow.lab1780 h 1219767446077951 39 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010478037603790439555333330252994366211925755949231469543155971864361578477642582761503206073 [1801040123010210,1823913138595273,1848659990710581,1875520781090563,1904778461849636,1936768841160048,1971893529897403,2010636889715370,2053588503755039,2101473390075715]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n844 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab272 FermatRank60Midwindow.lab1246) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n845 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n846 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n848 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab317 FermatRank60Midwindow.lab1269) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n848
