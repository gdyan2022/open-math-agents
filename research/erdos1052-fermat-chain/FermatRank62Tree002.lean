import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets19
import BinaryRank56Sets20
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets16
import FermatRank62Tree001

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n115 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab558 FermatRank60Midwindow.lab558) : False:=by
  exact c.finish FermatRank60Midwindow.lab558 FermatRank60Midwindow.lab558 h 3000000000000001 36 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238950577838280917253378641395476733785695563406463752278008196048006686275894847092060983 [17174501794779789,19854806459495212,23785138945102035,30105899618134559,41950854243270969,72182999194552028,312075211420921342]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n113 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab558 FermatRank60Midwindow.lab897) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n114 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n115 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n117 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab569 FermatRank60Midwindow.lab1339) : False:=by
  exact c.finish FermatRank60Midwindow.lab569 FermatRank60Midwindow.lab1339 h 2887385612654527 36 66482852982336744214165325194564559687378949662682887290629831526184501424253011499890318663880538237569417084928 33241426491168448425543426404146161398388211522014693484645344838041129848090452612646014587003368288836319850463 [15680234398144216,17952861098341914,21207374317013835,26255451184617259,35143680153089638,54943719297230528,137690693557384813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n118 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank60Midwindow.lab1328) : False:=by
  exact c.finish FermatRank56Midwindow.set330 FermatRank60Midwindow.lab1328 h 2887385612654527 37 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929329175275078841220602412794860196108989563489672762243522251372502861196442044142113 [11875293556115365,12999307060846772,14444638805201628,16372048027001826,19070997539499450,23120683630524389,29873527406496989,43391855229878662]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n116 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank60Midwindow.lab1339) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n117 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n118 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n112 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank60Midwindow.lab1356) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n113 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n116 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n100 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank58Midwindow.lab101) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n101 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n112 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n94 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set786) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n95 c (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n100 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n92 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set787) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n93 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n94 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n90 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set788) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n91 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n92 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n88 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set789) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n89 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n90 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n86 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set790) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n87 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n88 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n84 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set791) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n85 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n86 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n82 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set792) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n83 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n84 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n80 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set793) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n81 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n82 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n78 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set795) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:22557363029791∈X
  · exact n79 c (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n80 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n76 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set797) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n77 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n78 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n74 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set799) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5639340757447∈X
  · exact n75 c (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n76 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n72 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set805) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n73 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n74 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n70 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set807) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n71 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n72 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n121 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s260 FermatRank56Midwindow.set782) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n123 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s301 FermatWindowSuccessorSieve.s783) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n125 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s329 FermatWindowSuccessorSieve.s1209) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n127 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s351 FermatWindowSuccessorSieve.s779) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s372 FermatWindowSuccessorSieve.s781) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab1 FermatWindowSuccessorSieve.s1206) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab2 FermatRank58Midwindow.lab100) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab11 FermatRank58Midwindow.lab42) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab23 FermatRank58Midwindow.lab38) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab29 FermatRank58Midwindow.lab39) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n142 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab519 FermatRank58Midwindow.lab41) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab734 FermatRank60Midwindow.lab734) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n144
