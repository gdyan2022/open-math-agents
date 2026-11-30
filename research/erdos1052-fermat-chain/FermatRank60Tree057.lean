import BinaryChildSieveClash01
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets20
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets10
import FermatRank60Tree056

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1875 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab132 lab609) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1876 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1877 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1879 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab176 lab606) : False:=by
  exact c.finish lab176 lab606 h 1219767446077951 32 8923313635130169764994565974581611618778632650840572691181582886362221915834920170840702595634665133006001945589609136128 4461656817565107017676110762392111836989387933274367479467133666548197479614655004758642228273758709910621448628554179243 [6450050359788944,7485439909227323]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1880 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab36 lab585) : False:=by
  exact c.finish lab36 lab585 h 1219767446077951 33 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951389374982784617533586124546827762172332458144973229382263899394761631479258315096073764185770936487483 [2864625768848812,2990653942381791,3137597029319706]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1878 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab36 lab606) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1879 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1880 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1874 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab36 lab609) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1875 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1878 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1872 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab36 FermatWindowSuccessorSieve.s568) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1873 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1882 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab59 lab590) : False:=by
  exact c.finish lab59 lab590 h 1219767446077951 33 20538853652558331690146601742172631854841254464837530932277917352098916656706970460010022633341976576 10269426826279295375484055379778534237399058198482692712646576889075111455973863909915797668697225271 [2616305184961521,2713386886885301,2824974438303564]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1884 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab94 lab607) : False:=by
  exact c.finish lab94 lab607 h 152470918411831 33 344584784121360083365234609094406553917152371867543661357507991446311578115570692113207511884467142882492416 172292392060682811499532429034490285707566542836284141200598235484698089121978700060974152124990462443549371 [2052716519621296,3362181534871364,10476504282131481]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1885 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s416 lab602) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s416 lab602 h 152470918411831 34 10269426826279165845073300871086315927420627232418765466138958676049458328353485230005011316670988288 5134713413139715041111837103779683859398946416830576867532234696384843733783630860284160270957818309 [1321390696199142,1721274585142796,2537022354970201,5120087602064827]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1883 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s416 lab607) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1884 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1885 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1881 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s416 lab610) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1882 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1883 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1871 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s416 FermatWindowSuccessorSieve.s568) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1872 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1881 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1861 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s416 FermatWindowSuccessorSieve.s569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1862 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1871 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1889 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s518 FermatWindowSuccessorSieve.s817) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1891 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab66 lab682) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1893 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab114 lab698) : False:=by
  exact c.finish lab114 lab698 h 536010035268610 32 180661667297419635387392122732888223340115982741690731125805149819403804667056327026649339990883509407576183799808 90330833648709986218215576085210040068327946993165141836755975661300781504104813171036076552992948076308593597931 [17152321128595524,10552818304453992066169978440159]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1895 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab143 lab816) : False:=by
  exact c.finish lab143 lab816 h 535977621006096 32 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030340181568534293958325344606243850739005952256429294488381417897096675749244454590906496160752671 [17151283872195074,9608263251376130293561631655464]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1897 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab169 lab823) : False:=by
  exact c.finish lab169 lab823 h 207163124531071 32 66482852982336744214165325194564559687378949662682887290629831526184501424253011499890318663880538237569417084928 33241426491168537025057593018784137087392165927713438217825145299706984351106690522991756266343594300732193921829 [6450028556112070,231163122016211329]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1898 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 lab811) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s459 lab811 h 207163124531071 33 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948156663507204840081911072845669939047214708512150671917530171093938046537229220768706532134549 [2864621598463434,4781305900943325,16616475099217426]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1896 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 lab823) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1897 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1898 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1894 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 lab831) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1895 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1896 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1892 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 lab835) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1893 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1894 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1890 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 FermatWindowSuccessorSieve.s811) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1891 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1892 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1888 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s459 FermatWindowSuccessorSieve.s817) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1889 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1890 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1901 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s539 FermatWindowSuccessorSieve.s575) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1904 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab153 lab687) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1906 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab189 lab695) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1908 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab443 lab685) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1909 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab133 lab600) : False:=by
  exact c.finish lab133 lab600 h 1219767446077951 32 96993474065784755358789775749491060678993356070438383171927180113627276463840219171598481776496906699115072370180234412032 48496737032892468172473440376350975030691129744599260608946542869247313214885017993749178049204878225767559741903968469693 [17149329096503128,29632920658068617]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1907 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab133 lab685) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1908 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1909 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1905 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab133 lab695) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1906 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1907 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1903 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab133 lab699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1904 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1905 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1903
