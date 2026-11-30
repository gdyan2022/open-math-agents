import BinaryChildSieveSets10
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets14
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Tree023

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n817 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1347) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n818 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n819 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n813 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1389) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n814 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n817 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n811 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1390) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n812 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n813 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n809 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1392) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n810 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n811 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n807 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1401) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n808 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n809 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n805 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1402) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n806 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n807 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n803 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1403) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n804 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n805 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n801 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1404) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n802 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n803 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n799 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1405) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n800 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n801 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n797 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 FermatWindowSuccessorSieve.s1220) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n798 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n799 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n795 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 FermatWindowSuccessorSieve.s1225) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n796 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n797 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n822 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab49 FermatWindowSuccessorSieve.s1242) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n824 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab116 lab1123) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab205 lab1418) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab244 lab878) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n830 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab305 lab1115) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n832 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab338 lab1461) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n834 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab371 lab879) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n836 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab424 lab1419) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n839 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab511 lab1088) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n841 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab536 lab896) : False:=by
  exact c.finish lab536 lab896 h 7844835047897807 32 1744091776756339290346321144966270964194095029046025194833734405991450174448276311519458091054661632 872045888378169756334948303361330606441073770871475069576325383965154566879012498183247557288789409 [251034721532729840,3843032664282870594410521128747852]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n843 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab554 lab892) : False:=by
  exact c.finish lab554 lab892 h 3178334507993760 32 27905468428101428645541138319460335427105520464736403117339750495863202791172420984311329456874586112 13952734214050718712722029258879604814401193555667361159813776463385356742235374482613124379204012743 [101706704255800321,332263095118800436856093635351394]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n845 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab735 lab1345) : False:=by
  exact c.finish lab735 lab1345 h 2887385612654527 32 4155051508319604653665810075883555695373827140745359500113656966848042073318113241412073847783876684321728233472 2077525754159803395558852592201865292640513390357126238050935311538617794592818480760471398951204360985437950943 [62205679842669322,184426752477069890]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n846 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab485 lab1336) : False:=by
  exact c.finish lab485 lab1336 h 2887385612654527 33 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738614860744448680090429937231481324777046916944231783765688384190980700696942737026593 [24732979684997705,32391391092546785,48318007213188445]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n844 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab485 lab1345) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n845 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n846 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n842 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab485 lab1351) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n843 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n844 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n840 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab485 lab1355) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n841 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n842 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab485 lab1449) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n839 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n840 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n849 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab542 lab1085) : False:=by
  exact c.finish lab542 lab1085 h 1928819034553761 32 27905468428101428645541138319460335427105520464736403117339750495863202791172420984311329456874586112 13952734214050721556592905052806714058165741818330734913371989738520652555911364848119160344087334983 [61722209105720376,463699709887940811269056832390050]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n850 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab499 lab1059) : False:=by
  exact c.finish lab499 lab1059 h 1219767446077951 33 54502868023635602823322535780195967631065469657688287338554200187232817951508634734983065345458176 27251434011817848426664562082681268866340217857497774137234124923795912012507572500317137847016391 [19127879599682439,35343415437709153,362261163157477330]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n848 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab499 lab1085) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n849 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n850 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n853 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab556 lab894) : False:=by
  exact c.finish lab556 lab894 h 1219767446077951 32 1785949979398491433314632852445461467334753309743129799509744031735244978635034942995925085239973511168 892974989699246506215288943483094194727621364103418189825068525785700630246255432057469724967234957519 [36191388935346621,481666967451008853]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n853
