import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets03
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets04
import BinaryRank56Sets10
import FermatOrdinaryCountContext
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Tree148
import FermatRank62Tree149
import FermatRank62Tree150

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4829 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s214 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4830 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4853 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4867 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s312 FermatWindowSuccessorSieve.s633) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4869 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab6 FermatWindowSuccessorSieve.s631) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4870 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatRank60Midwindow.lab740) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s287 FermatRank60Midwindow.lab740 h 70368206127103 35 145935105843654350317597807683071606346915497246584124751551009099474055382242716286976 72967552921831843385922345103992312887718701566502097068810675658180591965257933056007 [547073714438617,683200249262568,928144033098836,1499259994075642,4346058599013867]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4868 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s631) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n4869 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4870 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4866 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s287 FermatWindowSuccessorSieve.s633) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4867 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4868 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4873 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s340 FermatWindowSuccessorSieve.s632) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4874 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s653) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4872 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s654) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n4873 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4875 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s697) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4871 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s700) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4872 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4875 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4865 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4866 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4871 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4880 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab5 FermatWindowSuccessorSieve.s555) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4883 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab29 lab720) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4884 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab12 lab711) : False:=by
  exact c.finish lab12 lab711 h 1219767446077951 33 6345065738004874060308838017311044997791813821940673689615455930505087405336477592190976 3172532869002450455356676866479075025641593994155593080966063526202886583739967210777877 [7798287330516998,9379020909857763,11959684656803540]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4882 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab12 lab720) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4883 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4884 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4886 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab22 lab716) : False:=by
  exact c.finish lab22 lab716 h 1219767446077951 33 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584974830691827637981482674894377748712419377651936252210516437562970800762618468931 [7797687543150288,9378126225608366,11958183004376114]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4887 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab7 lab701) : False:=by
  exact c.finish FermatRank60Midwindow.lab7 lab701 h 1219767446077951 34 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978512116280232153734599882985745652028597815322336518722526702704698813 [1843551674932903,1872570619779576,1904421267089913,1939539358177259]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4885 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab7 lab716) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4886 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4887 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4881 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab7 lab720) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4882 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4885 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4879 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab7 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:50153464778743∈X
  · exact n4880 c (admitChoice h (req 50153464778743 hp) (kill50153464778743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4881 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4888 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s309 FermatRank60Midwindow.lab589) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s309 FermatRank60Midwindow.lab589 h 50153464778743 35 24204504920978065720782615727657489768187766349566168554746459695835446950288687104 12102252460490416661098218325905453860033170421971186393274952976763153550093062317 [306098149828862,360155727803842,443162373194343,586875945447865,896285283758094]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4878 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s309 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n4879 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4888 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4889 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s550) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4877 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n4878 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4889 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4890 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s581) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4876 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s585) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4877 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4890 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4864 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4865 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4876 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4828 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4829 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4864 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4768 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s706) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n4769 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4828 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4766 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatRank56Midwindow.set412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n4767 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4768 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4891 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set172 FermatWindowSuccessorSieve.s707) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4891
