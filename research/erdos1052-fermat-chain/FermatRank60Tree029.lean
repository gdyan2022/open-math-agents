import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets20
import BinaryChildSieveSets30
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Tree028

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n980 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab494 lab1054) : False:=by
  exact c.finish lab494 lab1054 h 1443671237959933 33 5257786078933330810385454839302430867681600668529727308493605243299487184197256944904017284187243413504 2628893039466669313930163747599670852846721784472742404982659800985512928441878741389598977835169313583 [22194755139117344,40294183885013605,305476511233171904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n976 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab494 lab1055) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n977 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n980 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n974 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab494 lab1081) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n975 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n976 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n983 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab555 lab893) : False:=by
  exact c.finish lab555 lab893 h 1548477680224193 32 172287134234487383994710584174262054672190690706382104444718456612437596051775715570614838368247592173699072 86143567117243747628487866611285216420681013727838006570742287522750183374643104784618135296188361932352247 [49551285767174203,524058069798164776403457526233005]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n984 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab521 lab775) : False:=by
  exact c.finish lab521 lab775 h 1219767446077951 33 21031144315733323241541819357209723470726402674118909233974420973197948736789027779616069136748973654016 10515572157866679133575592864897012340641581695208453556309200475562499696067409737132408218856574518897 [19814866178617396,37843496019183192,1203442622787474125]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n982 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab521 lab893) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n983 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n984 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n986 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab546 lab886) : False:=by
  exact c.finish lab546 lab886 h 1219767446077951 33 336498309051733171864669109715355575531622442785902547743590735571167179788624444473857106187983578464256 168249154525866897626348891071594323578888571257158414921769812233382778393437007084652147372926771187319 [17813053327885248,30985364850508642,145596490366715951]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n988 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab572 lab1341) : False:=by
  exact c.finish lab572 lab1341 h 2887385612654527 33 50103721074411861463140527564183074192944164684702454605241627172682168841435166319327191025328812809430156166823936 25051860537205982147164981473035999938134745216439541163730940618870014300834943839196792860727134741752362229467919 [16079000977564199,18756972504934531,22799177329955670]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n989 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1330) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s363 lab1330 h 2887385612654527 34 41076453741666646956136365932050241153762505222888494597606290963277243626541069882062635032712839168 20538226870833382467854981986692761955617938117391901004662592498517590830164686258067773848609904369 [11837637521685838,13064853730724587,14682087461948010,16910389727796057]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n987 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1341) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n988 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n989 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n985 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1348) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n986 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n987 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n981 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1352) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n982 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n985 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n973 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1421) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n974 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n981 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n971 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1425) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n972 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n973 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n969 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1429) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n970 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n971 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n967 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1432) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n968 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n969 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n965 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1434) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n966 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n967 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n963 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 lab1437) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n964 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n965 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n961 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1226) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n962 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n963 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n959 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1232) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n960 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n961 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n957 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1234) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n958 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n959 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n955 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1301) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n956 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n957 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n953 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1302) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n954 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n955 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n992 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s409 FermatWindowSuccessorSieve.s831) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n994 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s445 FermatWindowSuccessorSieve.s836) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n996 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s474 FermatWindowSuccessorSieve.s833) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n998 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab29 FermatWindowSuccessorSieve.s801) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1000 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab54 lab678) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1002 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab82 lab692) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1005 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab321 lab632) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1007 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab448 lab689) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1009 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab534 lab787) : False:=by
  exact c.finish lab534 lab787 h 1219767446077951 32 990641476707364238182499426813973354190308365999545931843199006759653585748222647049921476312607928352768 495320738353682662211399892689295019954190283501014793423947307356041847284257683005607578623836530675759 [29183714914804249,112045411564383078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1009
