import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree017

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n625 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab481 lab732) : False:=by
  exact c.finish lab481 lab732 h 1219767446077951 32 99321317443363589487400730367478846135289196616128904368053432436354331098972384431716845339132832459893834107064560037920768 49660658721681982393528476690868597115845564868613367105656446393339873055490963711829615798987275764452353497302172432468757 [8468651930496351,10477173972541203]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n626 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab452 lab1261) : False:=by
  exact c.finish lab452 lab1261 h 1219767446077951 33 378874976896118183191940164973522003354170913438702200161944521554062327765126510336591716660561333521117209008134946816 189437488448060393656348853586753826380572012258769420088680646129143509672266367347828605052472564145825482311398893413 [4801188347875367,5286224303753889,5923218031423718,6796844137812246]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n624 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab452 lab1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n625 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n626 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n628 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab473 lab722) : False:=by
  exact c.finish lab473 lab722 h 1219767446077951 33 185000370151109228818492461680395242078768455639721647590498314120535424163513601630398715546602071188192505588875264 92500185075555292561587933095693596797605823144242201172334240165820208580566107736389124731588963498169437982952213 [4501210008109852,4914356893372138,5446522435033312]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n629 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab190 lab1253) : False:=by
  exact c.finish lab190 lab1253 h 1219767446077951 34 705709637880545450732000479425344622422328057584729418460176366482046111980688777447848984339388708623344467968 352854818940276404236981685137181114159495947138119485913348737352939726454428965841795221747503112857821161317 [3261072188852832,3435284810114755,3642007918735338,3891278384829227,4197738563693180]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n627 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab190 lab1266) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n628 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n629 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n623 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab190 lab1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n624 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n627 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n621 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab190 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n622 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n623 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n631 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab221 lab1210) : False:=by
  exact c.finish lab221 lab1210 h 1219767446077951 34 117047589777069765568392209295231921536283046229477975629113748021141585503399329069821255603948916647657472 58523794888535526014117261707364717785992983924507180960583389035807548289620755350447259015815617510138259 [3093464655112567,3244491836523936,3422000246678261,3633624034797799,3890243728609789]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab444 lab1279) : False:=by
  exact c.finish lab444 lab1279 h 323137607512171 34 30683323374520176625160607313489276839207382870780274443318394361254139790203113719679223229041584805683520339968 15341661687260294380646845282095672091946167748290933480378450267266187848638012820332413822233058472110605207253 [2531282532616398,3192332422796178,4418295194786151,7473561045959584,28481944702165969]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab19 lab1265) : False:=by
  exact c.finish FermatRank58Midwindow.lab19 lab1265 h 323137607512171 35 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917908588949845141013262045511282608380747674987647316838726900579326792300435589713916593877 [2060684619982197,2447805978323390,3056876535608987,4155479263555663,6730323485930841,19849638960479813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n632 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab19 lab1279) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n633 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n634 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n630 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab19 lab1285) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n631 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n632 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n620 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab19 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n621 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n630 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n638 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab278 lab1194) : False:=by
  exact c.finish lab278 lab1194 h 1219767446077951 33 352854818940272725366000239712672311211164028792364709230088183241023055990344388723924492169694354311672233984 176427409470137968488628077164204609821189582189666218183246075822711036258205014182459471472752498862681782911 [3625659551287448,3863817882441672,4154306800845139]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab224 lab1211) : False:=by
  exact c.finish lab224 lab1211 h 1219767446077951 34 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007585308584802952664549737318271585435479116677710451257953252215925280768282618208058443207024381 [2413659436417926,2487437322352899,2570934176081649,2666205870901796,2775932111013743]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n637 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab224 lab1225) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n638 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n639 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n641 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab273 lab1247) : False:=by
  exact c.finish lab273 lab1247 h 281474439839743 34 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030341321263461431089988028921143341297278980132500109051804550645760922903242523821510487980202633 [2252322954336645,2858923639759298,4004963543941684,6986128406289146,33911934805575205]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n643 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab325 lab1270) : False:=by
  exact c.finish lab325 lab1270 h 323137607512171 34 2692068625948125651290895383550051202477752905215184854355531183174309204027896032134433686597399553769472 1346034312974083356860690437440496081244018300776118591351792267212650716943601339429576146135397089502747 [2229052985905894,2714160082899583,3530527770972822,5193374582596440,10436644715635004]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n644 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab178 lab1294) : False:=by
  exact c.finish lab178 lab1294 h 281474439839743 35 21031786140219731650710120183984775019357444571993631674652587368549290656467937751050263176542184013824 10515893070110076986887855645498838384121651747593673884301351476316697851333198554907262185542153430043 [1743008078134214,2057176464928403,2543394293052287,3396282417627999,5281678381819253,12949867913137547]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n642 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab178 lab1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n643 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n644 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n640 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab178 lab1307) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n641 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n642 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab178 FermatRank58Midwindow.lab89) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n637 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n640 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n647 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab276 lab1192) : False:=by
  exact c.finish lab276 lab1192 h 1219767446077951 34 28576071722917423234470754222468730843819103083368646393826598637974019898290851823686829981432840978432 14288035861458935373878244734940728174971700832669040900077616456918182858746979997707627072965199933391 [2171078422806884,2223631028596255,2282329393834555,2348318543834411]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n648 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab211 lab1202) : False:=by
  exact c.finish lab211 lab1202 h 1219767446077951 35 3488290005238943265926605740047452495583386606856524217996410966549562975865582498008646237967876096 1744145002619507641049871298852306146682688157565328153115059471718513187055718686224619636733044461 [1695315716809175,1714980897363263,1736342650282316,1759630425580726,1785117002010364,1813129221429154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n646 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab211 lab1222) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n647 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n648 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n650 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab272 lab1246) : False:=by
  exact c.finish lab272 lab1246 h 281474439839743 35 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010478037603790439555333330252994366211925755949231469543155971864361578477642582761503206073 [1616318059111727,1878304284981056,2268241873197937,2910151121406868,4164834991484838,7710988803283499]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n652 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab317 lab1269) : False:=by
  exact c.finish lab317 lab1269 h 323137607512171 35 218018125327433954120412858752965780973961662928532763624775685409347685991598906125540389872992256 109009062663719354737766052796097037455893511625978814563304586554727360803886926368028034350337707 [1604640283451408,1816522151591850,2112347648575999,2554324978120167,3286295206679756,4733012352774636]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n653 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 lab1293) : False:=by
  exact c.finish FermatRank56Midwindow.set376 lab1293 h 281474439839743 36 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060311569819755623042995182708208130958961541147258618571841541198653328419921285082283 [1351409385174823,1516061444830254,1740607049757829,2064991589384814,2574836377509105,3492857892790360,5636413812209822]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n651 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 lab1297) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n652 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n653 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n649 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 lab1304) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n650 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n651 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n645 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 lab1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n646 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n649 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n645
