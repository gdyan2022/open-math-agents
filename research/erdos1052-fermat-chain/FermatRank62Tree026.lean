import BinaryChildSieveClash01
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Sets02
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets01
import FermatRank62Sets04
import FermatRank62Sets22
import FermatRank62Tree025

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n877 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab164 FermatRank60Midwindow.lab1305) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n878 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n879 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n875 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab164 FermatRank60Midwindow.lab1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n876 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n877 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n881 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab200 FermatRank60Midwindow.lab1218) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n882 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1300) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n880 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1308) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n881 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n882 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n874 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n875 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n880 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n864 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank58Midwindow.lab91) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n865 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n860 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set727) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n861 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n864 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n796 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n797 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n860 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n886 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab213 FermatRank60Midwindow.lab1205) : False:=by
  exact c.finish FermatRank60Midwindow.lab213 FermatRank60Midwindow.lab1205 h 1219767446077951 37 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384606149711685473822102318635812824837921525277803265131017095295033255805797600871 [1702023858868965,1720923785106744,1741365535931682,1763545803485851,1787696222071112,1814091488072256,1843059854553484,1874996852262583]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n887 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab8 FermatRank60Midwindow.lab1274) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n885 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab8 FermatRank58Midwindow.lab71) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n886 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n887 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n891 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab226 FermatRank60Midwindow.lab1213) : False:=by
  exact c.finish FermatRank60Midwindow.lab226 FermatRank60Midwindow.lab1213 h 1219767446077951 36 11026713091883522667687507491021009725348875899761397163440255726281970499698262147622640380302948572239757312 5513356545941864120718879470930889944992905653722984176781859483874950213887237266460206814367675006144712091 [1930993966020779,1963708434207421,1999577559488111,2039080762652437,2082799793167946,2131447569713621,2185907357558224]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n893 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab356 FermatRank60Midwindow.lab1281) : False:=by
  exact c.finish lab356 FermatRank60Midwindow.lab1281 h 323137607512171 36 2890586676758714166198273963726211573441855723867051698012882397110460874672901232426389439854136150521218940796928 1445293338379387556042167222049165838331233533302179403706053364225310574627888213102794265179654480333666395501197 [1707434694772500,1945568018866574,2282653136528856,2796541136820456,3675780338021461,5524883886703420,11922168121428746]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n894 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab186 lab1796) : False:=by
  exact c.finish FermatRank60Midwindow.lab186 lab1796 h 323137607512171 37 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948191975737687328917984766757425364237848557856622777208560044198129800297619863155394056172173 [1501807312054046,1671128783776807,1897258718335604,2214549208946440,2692041486199040,3492039964387587,5107890774910158,10086120442719253]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n892 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab186 FermatRank60Midwindow.lab1281) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n893 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n894 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n890 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab186 FermatRank58Midwindow.lab77) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n891 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n892 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n896 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab220 FermatRank60Midwindow.lab1209) : False:=by
  exact c.finish FermatRank60Midwindow.lab220 FermatRank60Midwindow.lab1209 h 1219767446077951 37 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670595990704520860030161200213184112911108732650352684603541403991215622214772773081050684971 [1468144668039267,1476496169292517,1485428838038794,1495005524875690,1505298481985171,1516391189362801,1528380623940493,1541380102192438]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n897 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab17 FermatRank60Midwindow.lab1278) : False:=by
  exact c.finish FermatRank58Midwindow.lab17 FermatRank60Midwindow.lab1278 h 281474439839743 38 436036250654867908240825717505931561947923325857065527249551370818695371983197812251080779745984512 218018125327440755328815353335025151615862270676689714879529529985466487454807113744288698528402813 [1218120115155425,1338499724853836,1494385528038764,1704203900209095,2001798304637942,2456818129383699,3239100073521852,4899971989917567,10815307164678922]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n895 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab17 FermatRank60Midwindow.lab1284) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n896 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n897 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n889 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab17 FermatRank58Midwindow.lab77) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n890 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n895 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n900 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab223 FermatRank60Midwindow.lab1224) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n902 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab136 lab1784) : False:=by
  exact c.finish lab136 lab1784 h 281474439839743 37 1314486633763733228169382511499048438709840285749601979665786710534330666029246109440641448533886500864 657243316881885875579056311783870237624824791167097515890062266353920156112508270596934714990369095377 [1262519006248403,1397853647650234,1576502112437109,1823219741444410,2186066351253096,2772270002961774,3879768832698765,6760645171782349]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n903 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab172 lab1810) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n901 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab172 FermatRank60Midwindow.lab1306) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n902 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n903 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n899 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab172 FermatRank58Midwindow.lab88) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n900 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n901 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n905 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab206 FermatRank60Midwindow.lab1220) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n906 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank60Midwindow.lab1302) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n904 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank60Midwindow.lab1309) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n905 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n906 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n898 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank58Midwindow.lab88) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n899 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n904 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n888 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank58Midwindow.lab92) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n889 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n898 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n884 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank56Midwindow.set728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n885 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n888 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n884
