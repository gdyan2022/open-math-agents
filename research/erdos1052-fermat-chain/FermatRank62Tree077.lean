import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets18
import FermatRank62Extra069
import FermatRank62Sets06
import FermatRank62Sets10
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Tree074
import FermatRank62Tree075
import FermatRank62Tree076

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2520 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab519 lab1760) : False:=by
  exact c.finish lab519 lab1760 h 1219767446077951 35 234095179554139531136784418590463843072566092458955951258227496042283171006798658139642511207897833295314944 117047589777070565800303262199154450943342651947393227028584660661545572766282758932889734535837468218464211 [5119348011012567,5650675532823539,6349632346032393,7310404274671785,8713998037802574,10958239272861395]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2521 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1485) : False:=by
  exact c.finish FermatRank58Midwindow.lab13 lab1485 h 980756872896511 36 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365062132786070735853589627632777862368314194367062100202548607516728404552295390905163636173 [4378408811483034,4859393867937983,5499016598067822,6391257688870372,7722599757572402,9922979691045567,14255567639272728]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2519 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank60Midwindow.lab1177) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n2520 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2521 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2511 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank60Midwindow.lab1182) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2512 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2519 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2503 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank60Midwindow.lab1184) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2504 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2511 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2459 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank60Midwindow.lab1185) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2460 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2503 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2447 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank60Midwindow.lab1186) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2448 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2459 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2421 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank58Midwindow.lab47) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n2422 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2447 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2526 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab647 FermatRank60Midwindow.lab647) : False:=by
  exact c.completeState row2526 (by simpa only [same2526] using h) (close2526)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2527 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab352 FermatRank60Midwindow.lab352) : False:=by
  exact c.finish FermatRank60Midwindow.lab352 FermatRank60Midwindow.lab352 h 3000000000000001 34 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445834933003529042521144807540410587395068253220734634329381032092958614911459413857829610896891 [22455447382738043,27947725114348468,37760671495674506,60298470797734313,165951333291780315]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2525 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab352 FermatRank60Midwindow.lab647) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2526 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2527 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2528 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab265 FermatRank60Midwindow.lab620) : False:=by
  exact c.finish FermatRank60Midwindow.lab265 FermatRank60Midwindow.lab620 h 1219767446077951 35 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682350277588825411110137415338555242986018189084008249858050548351825313178888859310357441179 [5519448938384340,6157875970130590,7018952959291696,8243752217911521,10124435409554772,13380487792439803]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2524 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab265 FermatRank60Midwindow.lab647) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2525 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2528 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2532 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab664 FermatRank60Midwindow.lab664) : False:=by
  exact c.finish FermatRank60Midwindow.lab664 FermatRank60Midwindow.lab664 h 3000000000000001 33 2230794369561815484835603840998903287640098224687915879157102919116814072494000825168287705065510376415922850855854800896 1115397184780910148616282502998509380860167462684120905147104205259451975558653387843230087995757364589678789567200893221 [15297203200319297,17544593052788575,20797128169983077,25923366866971851]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2533 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab400 FermatRank60Midwindow.lab400) : False:=by
  exact c.finish FermatRank60Midwindow.lab400 FermatRank60Midwindow.lab400 h 3000000000000001 34 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133360265852136815360679386393451218434439993423894978528608754235739627077897886713569617943771 [11420565550002877,12482259315434711,13850302663942624,15679645689714509,18250926611268586]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2531 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab400 FermatRank60Midwindow.lab664) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2532 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2533 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2534 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank60Midwindow.lab1492) : False:=by
  exact c.finish FermatRank60Midwindow.lab344 FermatRank60Midwindow.lab1492 h 721835618979967 35 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682351553375257850687974738594400269085989703766299146665500255990258103747997124730047786181 [4960642917766260,5996282189936894,7701601412175798,11036514294490778,20474084378378648,233005615549780871]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2530 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank60Midwindow.lab1494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2531 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2534 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2536 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab390 FermatRank60Midwindow.lab656) : False:=by
  exact c.finish FermatRank60Midwindow.lab390 FermatRank60Midwindow.lab656 h 1219767446077951 35 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917646247535960797412828144109822956616643572584904783675232707022592518646638151898406251899 [4484770923065320,4868018974048423,5353204245141844,5987235432298001,6851017377650774,8097063286501831]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2537 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1491) : False:=by
  exact c.finish FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1491 h 721835618979967 36 111625280167646184509651383681518479858668371419408774975885150929586015227698639936276679614972035072 55812640083823755456368771345628463569314396874686808603416665594718989979847564504733156155054385189 [3029629626143353,3334195893395664,3731373309445392,4270976800366703,5046353315094244,6255226403498418,8402187321465357]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2535 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1493) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2536 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2537 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2529 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2530 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2535 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2523 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1495) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2524 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2529 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2543 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab927 FermatRank60Midwindow.lab927) : False:=by
  exact c.finish FermatRank60Midwindow.lab927 FermatRank60Midwindow.lab927 h 3000000000000001 32 285541679303912382058957291647859620817932572760053232532109173646952201279232105621540826248385328181238124909549414514688 142770839651956349746972145900118234453138374766090549644637844734111954455225038014494990986477607546510970202217185566889 [28784898048181501,39827292390329433]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2544 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab839 lab839) : False:=by
  exact c.finish lab839 lab839 h 3000000000000001 33 8714040506100841737639077503901965967344133690187171402957433277800054970679690723313623847912149907874698636155682816 4357020253050428976801949701324395028424615212373096451017295648473668569178776800647810499436101486446387568550317267 [17733347343784948,20948338455689540,25958059239353584,34847221083330932]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2542 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab839 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2543 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2544 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2546 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1441 lab1441) : False:=by
  exact c.finish lab1441 lab1441 h 3000000000000001 33 234095179554139531136784418590463843072566092458955951258227496042283171006798658139642511207897833295314944 117047589777069991648440634790585023147582413530581593278162859706690254937520955901835319970470537151466839 [17084968308984679,20022661577538345,24508722803068852]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2547 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356) : False:=by
  exact c.finish FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356 h 3000000000000001 34 7144017930729355808617688555617182710954775770842161598456649659493504974572712955921707495358210244608 3572008965364687479897546755464812889660753893255773137172341683119445509974638972042034164048720547117 [12683116265319016,14058131651754350,15888285303960948,18444375318575284,22265171618706276]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2545 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab356 lab1441) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2546 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2547 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2541 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2542 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2545 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2548 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925) : False:=by
  exact c.finish FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925 h 1219767446077951 35 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647022573582263129176645118122810676914605358503285149173478832997379015446007076118616973 [4661798058493984,5083728777207755,5623553299212968,6338707858031500,7331171804636757,8801033208168090]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2540 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2541 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2548 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2540
