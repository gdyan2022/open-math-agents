import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets18
import FermatRank60Tree040

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1367 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab463 lab1183) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1368 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab342 lab1178) : False:=by
  exact c.finish lab342 lab1178 h 721835618979967 33 58523794888534882784196104647615960768141523114738987814556874010570792751699664534910627801974458323828736 29261897444267540738040708498479280008816313396586154690386555688011848649378144300093311154113621887063917 [9720000533920255,15922738255241579,49651827102663445]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1366 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab342 lab1183) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1367 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1368 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1364 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab342 lab1185) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1365 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1366 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1372 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab713 lab933) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1374 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab921 lab921) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1375 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab466 lab466) : False:=by
  exact c.finish lab466 lab466 h 3000000000000001 32 502715570168138573826631390224208311733573760954864016479328573214787826322687815183224393384617325456318797250035712 251357785084069435464016577076408042737638342808837839430377783415250531453825906441304445799252631630225785127843027 [54146153972584760,120313729738288493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1373 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab466 lab921) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n1374 c (admitChoice h (req 1334745081479167 hp) (kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1375 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1371 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab466 lab933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1372 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1373 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1376 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab381 lab928) : False:=by
  exact c.finish lab381 lab928 h 1219767446077951 33 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108281002320276923668448767352100559986060346236484385012904665423066783531380673510323839970194643 [7963871068760112,9627288296514734,12379911453749028]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1370 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab381 lab933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1371 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1376 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1378 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab439 lab1182) : False:=by
  exact c.finish lab439 lab1182 h 721835618979967 33 981866347984645652005139434031656858854636251864968782186188619560132473286499639029735143329330713781872650878976 490933173992325118387836204479532927050474369880426125823669022942115776254000940488909018251341869672793470197197 [7067221630930564,9743954291620377,16326696624410328]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1379 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1177) : False:=by
  exact c.finish FermatRank58Midwindow.lab13 lab1177 h 721835618979967 34 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365062132786070735853589627632777862368314194367062100202548607516728404552295390905163636173 [4135163877511754,4826813838954706,5869996653987097,7624024082491889,11190951400413589]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1377 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1182) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1378 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1379 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1369 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1184) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1370 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1377 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1363 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1185) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1364 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1369 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1357 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 lab1186) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1358 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1363 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1347 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab13 FermatRank58Midwindow.lab47) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1348 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1357 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1383 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab352 lab647) : False:=by
  exact c.finish lab352 lab647 h 1219767446077951 32 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445834933003529042521144807540410587395068253220734634329381032092958614911459413857829610896891 [21134538713165217,44650520627581393]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1384 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab265 lab620) : False:=by
  exact c.finish lab265 lab620 h 1219767446077951 33 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682350277588825411110137415338555242986018189084008249858050548351825313178888859310357441179 [5204051856190949,5795647971887614,6593561870849775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1382 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab265 lab647) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1383 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1384 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1387 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab400 lab664) : False:=by
  exact c.finish lab400 lab664 h 1219767446077951 32 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133360265852136815360679386393451218434439993423894978528608754235739627077897886713569617943771 [10748767576473296,14370099976057521]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1388 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab344 lab1492) : False:=by
  exact c.finish lab344 lab1492 h 721835618979967 33 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682351553375257850687974738594400269085989703766299146665500255990258103747997124730047786181 [4677177608179617,5643559708175900,7234837690225749]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1386 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab344 lab1494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1387 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1388 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1390 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab390 lab656) : False:=by
  exact c.finish lab390 lab656 h 1219767446077951 33 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917646247535960797412828144109822956616643572584904783675232707022592518646638151898406251899 [4228498298890159,4581664916751457,5028767624224156]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1391 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab195 lab1491) : False:=by
  exact c.finish lab195 lab1491 h 721835618979967 34 111625280167646184509651383681518479858668371419408774975885150929586015227698639936276679614972035072 55812640083823755456368771345628463569314396874686808603416665594718989979847564504733156155054385189 [2861316869135389,3143670413773055,3511880761830957,4012129721556600]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1389 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab195 lab1493) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1390 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1391 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1385 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab195 lab1494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1386 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1389 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1381 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab195 lab1495) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1382 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1385 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1395 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab356 lab927) : False:=by
  exact c.finish lab356 lab927 h 1219767446077951 32 7144017930729355808617688555617182710954775770842161598456649659493504974572712955921707495358210244608 3572008965364687479897546755464812889660753893255773137172341683119445509974638972042034164048720547117 [11937050602653191,16658599019919194]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1396 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab327 lab925) : False:=by
  exact c.finish lab327 lab925 h 1219767446077951 33 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647022573582263129176645118122810676914605358503285149173478832997379015446007076118616973 [4395409598008613,4784685907960240,5282731887139455]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1394 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab327 lab927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1395 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1396 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1394
