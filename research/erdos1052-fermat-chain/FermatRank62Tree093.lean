import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank62Extra084
import FermatRank62Sets00
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank62Sets19
import FermatRank62Tree092

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3029 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab435 lab1501) : False:=by
  exact c.finish FermatRank60Midwindow.lab435 lab1501 h 1443671237959903 34 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767116092167997844826897003933398663802740483661061076432863082834915205131588864996636835584104487 [10597095467988305,13117371902490094,17552815464909253,27424142090854285,68538155050046001]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3027 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3028 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3029 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3030 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964) : False:=by
  exact c.finish FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964 h 1219767446077951 35 82155414610233326760586406968690527419365017859350123729111669408395666626827881840040090533367906304 41077707305116941112701418707748208353656674515032715182638979815019550177720780760710722059280799783 [5176636622705404,5722635598919199,6443437405208648,7438985974956559,8903355973160098,11269701913522280]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3026 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3027 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3030 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3034 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab334 FermatRank60Midwindow.lab989) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3036 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab739 lab1510) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3038 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1488 lab1488) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3039 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab149) : False:=by
  exact c.completeState row3039 (by simpa only [same3039] using h) (close3039)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3037 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab149 lab1488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3038 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3039 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3035 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab149 lab1510) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3036 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3037 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3033 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab149 FermatRank60Midwindow.lab989) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3034 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3035 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3043 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab914 FermatRank60Midwindow.lab991) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3045 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1502 lab1502) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3046 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab349 lab349) : False:=by
  exact c.completeState row3046 (by simpa only [same3046] using h) (close3046)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3044 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab349 lab1502) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n3045 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3046 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3042 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab349 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3043 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3044 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3047 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab183 lab1512) : False:=by
  exact c.finish FermatRank60Midwindow.lab183 lab1512 h 1219767446077951 34 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739134452694550703590070425498511047954301848354268569662454364806855414097219864470066371651826301002843 [9275503034458928,11596276743352938,15795350856355475,25703015308396825,77668742795592401]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3041 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab183 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3042 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3047 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3049 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab317 FermatRank60Midwindow.lab986) : False:=by
  exact c.finish lab317 FermatRank60Midwindow.lab986 h 1219767446077951 34 739990189250230826546758134713910162801115065309965234691297893660277983916262715501155696602658854533432048844013568 369995094625117881687034734537406868823252995545000401631772780938950729620334886729967294407847183357461772555262187 [5096322971788875,5639436667286278,6359528094066278,7359938893344936,8843914408771153]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3050 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab85 lab1509) : False:=by
  exact c.finish FermatRank60Midwindow.lab85 lab1509 h 1219767446077951 35 1378339136485440333460938436377626215668609487470174645430031965785246312462282768452830047537868571529969664 689169568242727212936013354640301006405155514862282461297736506378096073245908435484102609915780659082959083 [3423251668916734,3615341005568756,3844119620401620,4121208902318035,4463717759009232,4897915093101197]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3048 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab986) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3049 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3050 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3040 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n3041 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3048 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3032 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab995) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n3033 c (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3040 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3053 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab162 lab1516) : False:=by
  exact c.finish lab162 lab1516 h 1219767446077951 34 168254289121757853205680961471878200154859556575949053397220698948394325251743502008402105412337472110592 84127144560879380653535390308562555421508078523559003924904543707749978428782374492617915996483213798687 [6299567310737300,7209383719817167,8516211727167730,10552433994367203,14165092050965064]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3055 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab329 lab1522) : False:=by
  exact c.finish lab329 lab1522 h 1219767446077951 34 705709637880545450732000479425344622422328057584729418460176366482046111980688777447848984339388708623344467968 352854818940275079468517789934010016764304042059370518377296581852035805114772108968493105419087491358073787167 [5096236784307084,5639327933201956,6359385498299882,7359741745670941,8843620258041792]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3056 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab139 lab1529) : False:=by
  exact c.finish FermatRank60Midwindow.lab139 lab1529 h 828652498124287 35 1314486633763733228169382511499048438709840285749601979665786710534330666029246109440641448533886500864 657243316881873333944102211941561364642649161723949846667685789114214483070950225918437265976506159903 [3423213892445454,3770433177955761,4224944745987381,4845566820111426,5743723136260470,7159191001897080]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3054 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab139 lab1534) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3055 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3056 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3052 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab139 FermatRank60Midwindow.lab1027) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3053 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3054 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3059 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab169 lab1518) : False:=by
  exact c.finish lab169 lab1518 h 1219767446077951 34 64924661115563226771645825385316952819706005529963757119755694849789552172122081542861639320195838122626383872 32462330557781889077517749449797044135155906656675018233084484350502167154875346976668366076676157934370827813 [4003454799819485,4300886651717225,4669482313173326,5138252413251802,5754455910392170]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3061 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab339 lab1524) : False:=by
  exact c.finish lab339 lab1524 h 1219767446077951 34 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907826982002829385634048909733202663503746056413298173970374583702735769541300682566123931368736914585399333 [3481089066456341,3688292380895725,3937297779850431,4242174449777739,4624103027534889]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3062 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab60 lab1531) : False:=by
  exact c.finish lab60 lab1531 h 828652498124287 35 507223914965337709153483010822788693903953168202841852498091366013980876344703762053606557189029985333018624 253611957482672232631915047386936485196950405687266630117403015631296520002956271310509309946415411962818597 [2627671265234658,2806901602197963,3025795778080112,3299158395170288,3650208788070703,4117549783075754]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3060 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab60 lab1536) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3061 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3062 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n3060
