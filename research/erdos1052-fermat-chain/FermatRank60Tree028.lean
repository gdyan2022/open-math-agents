import BinaryChildSieveSets09
import BinaryChildSieveSets11
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Clash03
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Tree023
import FermatRank60Tree024
import FermatRank60Tree025
import FermatRank60Tree026
import FermatRank60Tree027

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n939 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab279 lab1099) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n940 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n943 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n945 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab331 lab1442) : False:=by
  exact c.finish lab331 lab1442 h 245191092879871 34 6653182131791455422768864230980953079964046589073277263007104515043068597596268888547737468928 3326591065895769274398528974751843175759508047275315126091514858036516601713071628745926278777 [2721267903643276,3921231083589862,7377908083458392,119773798900452633]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n947 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab361 lab859) : False:=by
  exact c.finish lab361 lab859 h 281474439839743 34 106450914108663286764301827695695249279424745425172436208113672240689097561540302216763799502848 53225457054332348237718707666568651999209845124896559395789089794279613801872174841346103184583 [2567427459658877,3405534993249925,5213945289868576,11993810247837397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n949 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab403 lab1415) : False:=by
  exact c.finish lab403 lab1415 h 721835618979967 34 111621873712405714582164553277841341708422081858945612469359001983452811164689683937245317827498344448 55810936856203625727260712100481784198778698461376645833673349212976342117598867454252565680423834457 [2469394214330701,2664900389023800,2909660910843827,3224971468800509]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n950 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1420) : False:=by
  exact c.finish FermatRank56Midwindow.set346 lab1420 h 721835618979967 35 207911941618482981961527007218154783748876455908539914468972016095095893674883402767116795904 103955970809243291631187681382240381924194553389094313702783054368597842929389758925616583513 [2020635948804408,2133544509736929,2267953081827746,2430648915712027,2631612091683672,2886143188684822]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n948 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1424) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n949 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n950 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n946 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n947 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n948 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n944 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1442) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n945 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n946 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n938 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1444) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n939 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n944 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n928 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 lab1446) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n929 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n938 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n916 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab103) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n917 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n928 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n884 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab104) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n885 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n916 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n856 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n857 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n884 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n820 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1242) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n821 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n856 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n794 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n795 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n820 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n792 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n793 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n794 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n790 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n791 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n792 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n788 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank56Midwindow.set822) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n789 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n790 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n954 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s380 FermatWindowSuccessorSieve.s830) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n956 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s391 FermatWindowSuccessorSieve.s1027) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n958 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s442 FermatWindowSuccessorSieve.s1221) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n960 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s473 FermatWindowSuccessorSieve.s1232) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n962 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab28 FermatWindowSuccessorSieve.s1226) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n964 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab79 lab1105) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n966 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab235 lab840) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n968 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab283 lab1095) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n970 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab364 lab861) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n972 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab406 lab1416) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n975 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab537 lab1081) : False:=by
  exact c.finish lab537 lab1081 h 3570672584682253 32 2691986472413865374917352877722844604252979542287220381948725884569337438308995555790856849503868627714048 1345993236206933064416575626000202465755320695354358484581069560488489490626836689312468977596620516111279 [114261522709832102,500183557420804565805839176265521]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n978 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1055 lab1055) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n979 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab749 lab749) : False:=by
  exact c.finish lab749 lab749 h 3000000000000001 32 6413276297524718267281987528215433496696853079641914189470928278103317611703701288873880451242088039607059989353463808 3206638148762361272498634396461609340906629603169134269763031362945770701872152910111458525928275712527938302181108433 [47975339176878629,92904488381136655]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n977 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab749 lab1055) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n978 c (admitChoice h (req 1443671237959933 hp) (kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n979 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n977
