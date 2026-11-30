import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets11
import FermatRank60Sets18
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets18
import FermatRank64Extra331
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets08
import FermatRank64Tree091

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2975 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1495) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2976 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2981 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3001 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab927 FermatRank60Midwindow.lab927) : False:=by
  exact c.completeState row3001 (by simpa only [same3001] using h) (close3001)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3002 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab839 FermatRank62Midwindow.lab839) : False:=by
  exact c.finish FermatRank62Midwindow.lab839 FermatRank62Midwindow.lab839 h 3000000000000001 35 8714040506100841737639077503901965967344133690187171402957433277800054970679690723313623847912149907874698636155682816 4357020253050428976801949701324395028424615212373096451017295648473668569178776800647810499436101486446387568550317267 [18808095667650703,22257609609170136,27632772738666718,37170369155552994,58760258764954009,154452782003880984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3000 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab839 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3001 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3002 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3004 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1441 FermatRank62Midwindow.lab1441) : False:=by
  exact c.finish FermatRank62Midwindow.lab1441 FermatRank62Midwindow.lab1441 h 3000000000000001 35 234095179554139531136784418590463843072566092458955951258227496042283171006798658139642511207897833295314944 117047589777069991648440634790585023147582413530581593278162859706690254937520955901835319970470537151466839 [18120420933771629,21274077926134492,26089930725847488,34352365518452192,51823075128248449,113269185983872096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3005 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356) : False:=by
  exact c.finish FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356 h 3000000000000001 36 7144017930729355808617688555617182710954775770842161598456649659493504974572712955921707495358210244608 3572008965364687479897546755464812889660753893255773137172341683119445509974638972042034164048720547117 [13429181927984840,14910139630648553,16881303135458508,19634335016547883,23749516393286695,30570107137254303,44070388658230376]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3003 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank62Midwindow.lab1441) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3004 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3005 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2999 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3000 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3003 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3006 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925) : False:=by
  exact c.finish FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925 h 1219767446077951 37 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647022573582263129176645118122810676914605358503285149173478832997379015446007076118616973 [4928186518979354,5382771646455270,5964374711286482,6734877099158469,7804150630742354,9387768755379296,11974371957129563,16958408918085486]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2998 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2999 c card cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3006 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3011 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1464 FermatRank62Midwindow.lab1464) : False:=by
  exact c.finish FermatRank62Midwindow.lab1464 FermatRank62Midwindow.lab1464 h 3000000000000001 34 1197648607671116919719412804187784199035137861657782313422355635464106205634288337536851173696907575531879792260622747496613937152 598824303835559888706897534190385296611987206901975352446017948018826288340026674381151219084318643094502149650498181641415969449 [14249267841075076,16075962918594921,18610917829170431,22365110291555431,28496681095537203]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3012 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab414 lab414) : False:=by
  exact c.finish lab414 lab414 h 3000000000000001 35 36549334950900784903546533330926031464695369313286813764109974226809881763741709519557225759793322007198479988422325057880064 18274667475450449748232940890890971631448897931415210739380657274661813623727497111684757175330161010500175834056912599988947 [11163226581144124,12134359162096853,13367751521568275,14986225036398302,17203480877310296,20427234612868099]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3010 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab414 FermatRank62Midwindow.lab1464) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3011 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3012 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3014 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab680 lab680) : False:=by
  exact c.finish lab680 lab680 h 3000000000000001 35 981866347984645652005139434031656858854636251864968782186188619560132473286499639029735143329330713781872650878976 490933173992324399893044739361180300047164762038581911851046768637999330306709946892952963768526469278949540717399 [10917316905096209,11836039191149851,12995967229168337,14506445963116380,16554677121569962,19490020904361893]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3015 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab407 FermatRank62Midwindow.lab407) : False:=by
  exact c.finish FermatRank62Midwindow.lab407 FermatRank62Midwindow.lab407 h 3000000000000001 36 29964182982929859985508405579579371913288459834746361761053119493412245888870228241874241434610922661800312832 14982091491464989248763533171027590661928623246539088754045735343551048097050418708642581683207803141937962797 [9102119764521603,9663731649244331,10339198767423839,11167049209811839,12205404856575689,13546251398657357,15344305930690345]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3013 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab407 lab680) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3014 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3015 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3009 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab407 FermatRank62Midwindow.lab1464) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3010 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3013 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3017 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab258 FermatRank62Midwindow.lab1473) : False:=by
  exact c.finish lab258 FermatRank62Midwindow.lab1473 h 1219767446077951 36 28576071722917423234470754222468730843819103083368646393826598637974019898290851823686829981432840978432 14288035861458801647072673833057309854628658158386295455449250486806246847805571348779472659385263231149 [5713320233127269,6385420844862096,7293933800162185,8590216809518840,10589886452289653,14078605688671532,21706190632749785]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3018 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab348 lab684) : False:=by
  exact c.finish FermatRank60Midwindow.lab348 lab684 h 1219767446077951 37 55812640083823092254825691840759239929334185709704387487942575464793007613849319968138339807486017536 27906320041911755643685226764563794179603917357110735203846116676267711817268053064420412748272246573 [4928179705650100,5382763292422665,5964364161383733,6734863251798935,7804131473909539,9387740168885308,11974323947375393,16958309415622277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3016 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab348 FermatRank62Midwindow.lab1473) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n3017 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3018 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3008 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab348 FermatRank60Midwindow.lab939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3009 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3016 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3020 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab360 FermatRank62Midwindow.lab1463) : False:=by
  exact c.finish FermatRank62Midwindow.lab360 FermatRank62Midwindow.lab1463 h 1219767446077951 37 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108283174027195543836966505894887518166786743014898878062340807581673605660394706273561444038634893 [4213054783849370,4521251140681372,4900197423708639,5377414671447177,5996824349562834,6833103779479726,8024319913939297,9857307784651647]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3021 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank62Midwindow.lab1472) : False:=by
  exact c.finish FermatRank60Midwindow.lab233 FermatRank62Midwindow.lab1472 h 828652498124287 38 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309746573449412766263729666392584056243922056427342053081434429304644311675140886057610637 [3080678104186231,3324895840177423,3628523944522796,4016243433588040,4528603828251293,5237218840986405,6281560220131157,7974282089853350,11191028271562598]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3019 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3020 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3021 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3007 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n3008 c card cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3019 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2997 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab943) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2998 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3007 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3027 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1461 FermatRank62Midwindow.lab1461) : False:=by
  exact c.finish FermatRank62Midwindow.lab1461 FermatRank62Midwindow.lab1461 h 3000000000000001 34 4568666868862598112943316666365753933086921164160851720513746778351235220467713689944653219974165250899809998552790632235008 2284333434431304937877156380912557051387194620176907669051942625620842387560127807436101720492386040555606934499712384270409 [13205574211206015,14723354932426231,16771456343327467,19686660488023420,24167490605617045]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3028 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab383 lab383) : False:=by
  exact c.finish lab383 lab383 h 3000000000000001 35 139424648097613467802225240062431455477506139042994742447318932444800879530875051573017981566594398525995178178490925056 69712324048806965616306843613315842100744305514858224225842289760568386709180497234973740016738108849227495273124315827 [10529872026233864,11369170019269064,12419039218188117,13770091648099506,15573634325273523,18102710582632135]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3026 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab383 FermatRank62Midwindow.lab1461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3027 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3028 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3030 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab678 lab678) : False:=by
  exact c.finish lab678 lab678 h 3000000000000001 35 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433122606180586689176302331304563015161322543983603225294452179161698963409020283523527894213586359 [10310800745025302,11106881083243789,12097518935929331,13363966179434820,15040035166573261,17362798558000519]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3031 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab278 FermatRank62Midwindow.lab278) : False:=by
  exact c.finish FermatRank62Midwindow.lab278 FermatRank62Midwindow.lab278 h 3000000000000001 36 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445835083290590256526432204040189140100826596880535829374096722920444528396277734882030835193677 [8687876192597154,9185454557308564,9778435628083852,10497166620121897,11386392469563777,12514943288389201,13994459865896333]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3029 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab278 lab678) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n3030 c card cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3031 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3029
