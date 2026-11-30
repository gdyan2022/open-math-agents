import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Extra040
import FermatRank62Extra041
import FermatRank62Sets13
import FermatRank62Sets19
import FermatRank62Tree033
import FermatRank62Tree034

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1157 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1354) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1158 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1143 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1423) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1144 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1157 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1426) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1142 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1143 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1430) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1140 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1141 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1443) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1138 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1139 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1445) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1136 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1137 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1447) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1134 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1135 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatRank60Midwindow.lab1448) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1132 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1133 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab4 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1130 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1131 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1175 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab267 FermatRank60Midwindow.lab648) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1177 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab345 FermatRank60Midwindow.lab1097) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1179 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab392 FermatRank60Midwindow.lab658) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1182 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1102 FermatRank60Midwindow.lab1064) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1184 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1551 lab1551) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1185 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab504 FermatRank60Midwindow.lab504) : False:=by
  exact c.completeState row1185 (by simpa only [same1185] using h) (close1185)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1183 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab504 lab1551) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n1184 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1185 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1181 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab504 FermatRank60Midwindow.lab1064) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1182 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1183 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1188 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab890 FermatRank60Midwindow.lab890) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1189 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab551 FermatRank60Midwindow.lab551) : False:=by
  exact c.completeState row1189 (by simpa only [same1189] using h) (close1189)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1187 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab551 FermatRank60Midwindow.lab890) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1188 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1189 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1191 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab614 FermatRank60Midwindow.lab614) : False:=by
  exact c.completeState row1191 (by simpa only [same1191] using h) (close1191)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1192 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab215) : False:=by
  exact c.finish FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab215 h 3000000000000001 35 14287599835187931466517062819563691738678026477945038396077952253881959829080279543967400681919788089344 7143799917593977687237535511954222171612108519525844015576877852136640024896297757484558127190676724049 [20916298834888948,25373080057088540,32781363618989309,47524550178224901,91175701985741070,4498066168235021252]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1190 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab614) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1191 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1192 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1186 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab890) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n1187 c (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1190 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1180 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab1090) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1181 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1178 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab1093) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1179 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1180 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1176 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab1097) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1177 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1178 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1174 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab215 FermatRank60Midwindow.lab1098) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1175 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1176 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1195 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab349 FermatRank60Midwindow.lab710) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1197 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab455 FermatRank60Midwindow.lab705) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1199 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab617 FermatRank60Midwindow.lab617) : False:=by
  exact c.completeState row1199 (by simpa only [same1199] using h) (close1199)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1200 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab255 FermatRank60Midwindow.lab255) : False:=by
  exact c.finish FermatRank60Midwindow.lab255 FermatRank60Midwindow.lab255 h 3000000000000001 35 223243747424811429164329106555682683416844163717891224938718003966905622329379367874490635654996688896 111621873712405951850333023518961287121984498838635765891245862585855772560942279815451969112445749017 [16465611907078072,18969944342521900,22618610514450775,28428215616555169,39126154155363245,65362957085664356]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n1200
