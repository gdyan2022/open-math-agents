import BinaryChildSieveClash01
import BinaryChildSieveSets10
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets26
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets08
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank60Tree048
import FermatRank60Tree049
import FermatRank60Tree051
import FermatRank60Tree055
import FermatRank60Tree056
import FermatRank60Tree057
import FermatRank60Tree058
import FermatRank60Tree059

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1967 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatWindowSuccessorSieve.s1251) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1968 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1971 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1965 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatWindowSuccessorSieve.s1253) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1966 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1967 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1925 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatWindowSuccessorSieve.s1254) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1926 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1965 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1976 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s536 FermatWindowSuccessorSieve.s1044) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s536 FermatWindowSuccessorSieve.s1044 h 180458904744991 33 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951390529931039410343210077293052989437136817143859326086418234192706762978361428046910958076037227053183 [2242423622624848,3487817323475042,8532036693546931]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1979 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab152 lab1162) : False:=by
  exact c.finish lab152 lab1162 h 180458904744991 32 387973896263139021435159102997964242715973424281753532687708720454509105855360876686393927105987626796460289480720937648128 193986948131571164490084554496453800112539782133358579520586215894748457247803022494525134521664808969050072910409683197257 [3753589034423465,10389623454044066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1981 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab187 lab1165) : False:=by
  exact c.finish lab187 lab1165 h 180458904744991 32 149708360292324046263983072181806207756358776167804869603654711306402451321896276048951369038723434024110423937577119832392859648 74854180146162892985688593090720786790472704916352727778381999303071546628421614432661139131678893478606867967686492943768844243 [2753720278227720,5099342551548438]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1982 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab126 lab1159) : False:=by
  exact c.finish lab126 lab1159 h 180458904744991 33 12124184258223094419848721968686382584874169508804797896490897514203409557980027396449810222062113337389384046272529301504 6062092129111657414338018458019612117466609142393927329101902341304352488245577270703852561478969733794561564949688352483 [1815254340742260,2532077700414869,4368402932147932,19292764160049879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1980 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab126 lab1165) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1981 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1982 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1978 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab126 lab1168) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1979 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1980 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1984 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab144 lab1529) : False:=by
  exact c.finish lab144 lab1529 h 180458904744991 33 11562523134444326801155778855024702629923028477482602974406144632533464010219600101899919721662629449262031599304704 5781261567222268500349036866422386207247144589135699070940700079441508404091799828744426663827087391061716484789303 [1815243074608577,2532055094776851,4368333478773867]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1985 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s494 lab1532) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s494 lab1532 h 152470918411831 34 361328847951385212536118089219521957185094639921331342950192019766670750319362503184372491301957170289438487478272 180664423975697634787704581374411406388685122218973610553603012918424202403862153582667113929026043425201318560157 [1221550445890330,1551127101901205,2174470763770337,3800138804408495,18762089963769262]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1983 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s494 lab1535) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1984 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1985 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1977 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s494 FermatWindowSuccessorSieve.s1279) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1978 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1983 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1975 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s494 FermatWindowSuccessorSieve.s1281) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1976 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1977 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1987 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s529 FermatWindowSuccessorSieve.s1042) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s529 FermatWindowSuccessorSieve.s1042 h 180458904744991 34 10269426826279165845073300871086315927420627232418765466138958676049458328353485230005011316670988288 5134713413139731453663253880690719378997184258716387661623508048389605579094990368854391347359809409 [1175378252619417,1411135033899849,1793319635427209,2519797762319633]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1990 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab148 lab1161) : False:=by
  exact c.finish lab148 lab1161 h 180458904744991 33 5513356545941761333843753745510504862674437949880698581720127863140985249849131073811320190151474286119878656 2756678272970943342240761739788558925477624894529904747712612200408618412787455507747391641924248720314966711 [1451454649559125,1861072764526400,2660269141792355]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1991 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab77 lab1163) : False:=by
  exact c.finish lab77 lab1163 h 152470918411831 34 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030342811108720065310045149410138793549990878393238389978202799679837445100776085265386855011713309 [1049709663328783,1277520858659979,1660383756749281,2438252200359740,4873771383939915]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1989 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab77 lab1167) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1990 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1991 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1993 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab137 lab1528) : False:=by
  exact c.finish lab137 lab1528 h 180458904744991 34 164310829220466653521172813937381054838730035718700247458223338816791333253655763680080181066735812608 82155414610235987776222001174556799163730054839776578308837344567537882892605710506126223515411508169 [1049706006753425,1229114663350750,1501842172430631,1966289197469281]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1994 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 lab1530) : False:=by
  exact c.finish FermatRank56Midwindow.set352 lab1530 h 152470918411831 35 5134713413139582922536650435543157963710313616209382733069479338024729164176742615002505658335494144 2567356706569899403516531647839957735164579214206286235200917196818039925458852289501952219255373411 [832458895594817,958138095996783,1140808136433447,1430600157641560,1960833072120340,3242899988966464]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1992 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 lab1534) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1993 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1994 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1988 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1278) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1989 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1992 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1986 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1280) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1987 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1988 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1974 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1281) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1975 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1986 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1924 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1925 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1974 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1886 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1283) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n1887 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1924 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1860 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1284) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61298357828293∈X
  · exact n1861 c (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1886 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1808 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1285) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n1809 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1860 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1710 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n1711 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1808 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1624 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1315) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n1625 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1710 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1598 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1316) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n1599 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1624 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1576 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1317) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n1577 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1598 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1576
