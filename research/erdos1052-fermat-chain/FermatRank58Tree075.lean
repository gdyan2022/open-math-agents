import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets16
import BinaryChildSieveSets24
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets14
import FermatRank58Context
import FermatRank58Tree074

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1226 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s27 FermatWindowSuccessorSieve.s1096) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s27 FermatWindowSuccessorSieve.s1096 h 34360786951 33 1869373742535265400829183665280409039609679137384769036450431737266176 934686871334208596171254446366580490253187992192141065047592876525899 [463300814858,759642504286,2380561830369]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1224 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s27 FermatWindowSuccessorSieve.s1099) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1225 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1226 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1222 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s27 FermatWindowSuccessorSieve.s1101) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1223 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1227 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set100 FermatWindowSuccessorSieve.s1133) : False:=by
  exact c.finish FermatRank56Midwindow.set100 FermatWindowSuccessorSieve.s1133 h 16636960663 34 57048759232643597437414052285168732898244602581322297254957023232 28524379623955787499229202911075392958433400319903057662567661219 [127040913354,159018376563,217072696208,355061086394]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1221 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set100 FermatWindowSuccessorSieve.s1137) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1222 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1227 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1211 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set100 FermatWindowSuccessorSieve.s1139) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1212 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1221 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1189 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set100 FermatRank56Midwindow.set569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1190 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1231 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s40 FermatWindowSuccessorSieve.s667) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1233 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s64 FermatWindowSuccessorSieve.s967) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s64 FermatWindowSuccessorSieve.s967 h 42082615073 32 7840841405730156068745101431774858702649570664114278933878524464973656096768 3920420702958238136141120165621750728601126410108877000795552190227008450597 [1346643682360,221053113204713805984210]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1235 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s83 FermatWindowSuccessorSieve.s964) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s83 FermatWindowSuccessorSieve.s964 h 38966390584 32 16838335634058026623872129844321613080020415696537436110507109838388543475347764543488 8419167817245075607953116781474367040675832194687447079973696219590651499143832548679 [1246924498713,215206427625886236725824]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1236 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s18 FermatWindowSuccessorSieve.s961) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s18 FermatWindowSuccessorSieve.s961 h 34360786951 33 980105175716269508593137678971857337831196333014284866734815558121707012096 490052587899235422879088261900477091776530876496916726972682949828690299577 [393466480191,584293759367,1207916304459]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1234 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s18 FermatWindowSuccessorSieve.s964) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1235 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1236 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1232 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s18 FermatWindowSuccessorSieve.s967) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1233 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1234 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1230 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s18 FermatWindowSuccessorSieve.s972) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1231 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1232 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1238 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s29 FermatWindowSuccessorSieve.s665) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s29 FermatWindowSuccessorSieve.s665 h 16636960663 33 7477494970141061603316734661121636158438716549539076145801726949064704 3738747485520282339835305795702292177615535843401373917952288449120207 [274326281400,531671189675,385365142022365]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1239 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s5 FermatWindowSuccessorSieve.s965) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s5 FermatWindowSuccessorSieve.s965 h 16636960663 34 228195036930574389749656209140674931592978410325289189019828092928 114097518501421537301186758239352115391671816651805408975390192967 [107358135462,128609908255,162864178089,227313377533]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1239
