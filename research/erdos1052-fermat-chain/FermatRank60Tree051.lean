import BinaryChildSieveClash01
import BinaryChildSieveSets09
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets25
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank60Sets13
import FermatRank60Tree050

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1670 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatWindowSuccessorSieve.s1020) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1671 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1672 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1668 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatWindowSuccessorSieve.s1022) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1669 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1670 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1685 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s537 FermatWindowSuccessorSieve.s1007) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1687 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab128 lab997) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1689 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab145 lab1029) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1691 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab174 lab1036) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1693 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab312 lab971) : False:=by
  exact c.finish lab312 lab971 h 1219767446077951 32 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151109384339937964616621926306597100595502323298988639112973064568405491426576205148991290511871139972796011 [38065565978318605,1488497157418597612]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1695 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab430 lab978) : False:=by
  exact c.finish lab430 lab978 h 1219767446077951 32 1551895585052556085740636411991856970863893697127014130750834881818036423421443506745575708423950507185841157922883750592512 775947792526279684037327086213161358795365235909421061951045912330986144237580311585809936750464258270001119064533831609451 [15129678592419977,23934161051958079]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1696 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 lab1008) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s499 lab1008 h 828652498124287 33 2890630783611081700288944713756175657480757119370650743601536158133366002554900025474979930415657362315507899826176 1445315391805549041857797030701774228835555676137919614647648262211175906988445153835768495808533827826044462001259 [5822397102926236,7173295272127170,9526116468176399]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1694 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 lab1015) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1695 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1696 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1692 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 lab1023) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1693 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1694 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1690 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 lab1036) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1691 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1692 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1688 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 lab1045) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1689 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1690 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1686 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s1018) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1687 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1688 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1684 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s1021) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1685 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1686 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1699 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab435 lab980) : False:=by
  exact c.finish lab435 lab980 h 1219767446077951 32 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767116092167997844826897003933398663802740483661061076432863082834915205131588864996636835584104487 [9973736911047816,12978324993921092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1700 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab57 lab964) : False:=by
  exact c.finish lab57 lab964 h 1219767446077951 33 82155414610233326760586406968690527419365017859350123729111669408395666626827881840040090533367906304 41077707305116941112701418707748208353656674515032715182638979815019550177720780760710722059280799783 [4880828815693667,5386009975453363,6052926047317215]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1698 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab57 lab980) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1699 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1700 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1703 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab149 lab989) : False:=by
  exact c.finish lab149 lab989 h 1754076431836014 32 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767057908046184552145756230401904627050602254935512562486869454325507326275246096543650165614338657 [56130445818752461,167795842142296837016908537336152]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1705 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab183 lab991) : False:=by
  exact c.finish lab183 lab991 h 281474439839743 32 17019610363478206518826323249808527279969011113646819146401236870703232364608770943971921577953417788817770773741568 8509805181739134452694550703590070425498511047954301848354268569662454364806855414097219864470066371651826301002843 [8729885208902520,274703523078082325]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1706 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab85 lab986) : False:=by
  exact c.finish lab85 lab986 h 281474439839743 33 1378339136485440333460938436377626215668609487470174645430031965785246312462282768452830047537868571529969664 689169568242727212936013354640301006405155514862282461297736506378096073245908435484102609915780659082959083 [3227637287835777,4796539267566000,9939859832354553]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1704 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab85 lab991) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1705 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1706 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1702 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab85 lab995) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1703 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1704 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1708 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab139 lab1027) : False:=by
  exact c.finish lab139 lab1027 h 207163124531071 33 1314486633763733228169382511499048438709840285749601979665786710534330666029246109440641448533886500864 657243316881873333944102211941561364642649161723949846667685789114214483070950225918437265976506159903 [3227601670020000,5929004527752753,54378125774559825]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1709 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 lab1031) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s389 lab1031 h 152470918411831 34 41077707305116663380293203484345263709682508929675061864555834704197833313413940920020045266683953152 20538853652558739969829947007859147117295644959501584575250703946944069599110701543507877328615281557 [1710398662175054,2477518621506964,4732921937656331,153068844921818895]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1707 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 lab1043) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n1708 c (admitChoice h (req 103582970397343 hp) (kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1709 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1701 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 lab1046) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1702 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1707 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1697 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1019) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1698 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1701 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1683 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1021) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1684 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1697 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1667 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1022) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1668 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1683 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1649 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1023) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n1650 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1667 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1625 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1024) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n1626 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1649 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1625
