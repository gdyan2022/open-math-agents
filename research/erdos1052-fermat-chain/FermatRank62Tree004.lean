import BinaryChildSieveSets10
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank62Extra009
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Tree003

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n176 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab759 FermatRank60Midwindow.lab759) : False:=by
  exact c.completeState row176 (by simpa only [same176] using h) (close176)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n177 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab579 lab579) : False:=by
  exact c.finish lab579 lab579 h 3000000000000001 34 746615016408607099199307584734439418157985919820326845971003540402323619528291714020666886023485495818846208 373307508204304090931562119292104326986179378386758173117075499544737112636164183296788216134733987634400823 [23446715561575624,29549685378407390,40846032329494089,68874120341378932,256930355221641668]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n175 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab579 FermatRank60Midwindow.lab759) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n176 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n177 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n179 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1052 lab1052) : False:=by
  exact c.finish lab1052 lab1052 h 3000000000000001 34 73753092163936292027906564137867210437968097881443613642300050148610693195654620760450887119456230685179847343341568 36876546081968213758126477840944903126366794335578200263783879646440929127904446841070134420204590745966874413164993 [18507902711626429,21945578419505870,27341396964115037,37034687646262021,59556924601725319]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab488 FermatRank60Midwindow.lab488) : False:=by
  exact c.finish FermatRank60Midwindow.lab488 FermatRank60Midwindow.lab488 h 3000000000000001 35 60464879925335319785183728612128060044320523163780795163668443733833187305537301692842230008076304384 30232439962667740216602374239228984515827663565621112715923514070502563062004117092844476100815918143 [13173338731169529,14632793265188535,16581124513351885,19313390820767149,23421890282479067,30296455795956939]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n178 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab488 lab1052) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n179 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n180 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n174 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab488 FermatRank60Midwindow.lab759) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n175 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n178 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n183 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab752 FermatRank60Midwindow.lab752) : False:=by
  exact c.finish FermatRank60Midwindow.lab752 FermatRank60Midwindow.lab752 h 3000000000000001 34 7114817904438866465366342173412032673230558839433220111071253881489310639366734683932973706820148627752347337257933340672 3557408952219441307734323468726360997742740245374277326246050536040819924979544610280188485772831084176488230945830043319 [14978469125831108,17040247724456517,19959354880041057,24410892370988075,32031038007843149]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n184 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab566 lab566) : False:=by
  exact c.finish lab566 lab566 h 3000000000000001 35 5832929815692242962494590505737807954359264998596303484148465159393153277564779015786460047058480436084736 2916464907846130492404377342853719166636908247685570460314377526918236742628021520387084982293532551549769 [11327765218685957,12334840254461991,13618993025354025,15312812260720083,17649537431500971,21080937192536315]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n182 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab566 FermatRank60Midwindow.lab752) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n183 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n184 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n186 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab706 lab706) : False:=by
  exact c.finish lab706 lab706 h 3000000000000001 35 576196032530752281468020032327087581546625764698778231580469141786021040591051724691022555620751802227967557369856 288098016265377142367237524915351864321921191312923472812245941159606103807334892411981305794527609732125563609279 [10066988886109107,10816394153465118,11743591528890379,12920366612920473,14463160777361764,16574189677693927]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n187 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatWindowSuccessorSieve.s419) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s419 FermatWindowSuccessorSieve.s419 h 3000000000000001 36 472381874416682185821747879782250469096254087217037462216159716670571775824510169475329921938096128 236190937208342107714284784475971045949060992000067051654081211162376618564073788716519976620433729 [8378838352961068,8831236381061229,9366722384386055,10010500976788450,10799117922003657,11787647524904100,13063139348988743]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n185 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 lab706) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n186 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n187 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatRank60Midwindow.lab752) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n182 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n185 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n173 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatRank60Midwindow.lab759) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n174 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n181 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatRank60Midwindow.lab760) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n172 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n173 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatRank60Midwindow.lab761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n170 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n171 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatWindowSuccessorSieve.s784) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n168 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n169 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n190 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab47 FermatWindowSuccessorSieve.s1214) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n192 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab115 FermatRank60Midwindow.lab909) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n195 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab486 FermatRank60Midwindow.lab772) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n197 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab490 FermatRank60Midwindow.lab763) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n199 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab514 FermatRank60Midwindow.lab753) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n201 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab615 FermatRank60Midwindow.lab615) : False:=by
  exact c.completeState row201 (by simpa only [same201] using h) (close201)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n202 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab229 FermatRank60Midwindow.lab229) : False:=by
  exact c.completeState row202 (by simpa only [same202] using h) (close202)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n200 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab229 FermatRank60Midwindow.lab615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n201 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n202 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n198 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab229 FermatRank60Midwindow.lab753) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n199 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n196 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab229 FermatRank60Midwindow.lab763) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n197 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n198 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n194 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab229 FermatRank60Midwindow.lab772) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n195 c (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n196 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab515 FermatRank60Midwindow.lab773) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n208 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab577 lab1156) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n210 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1020 lab1020) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n210
