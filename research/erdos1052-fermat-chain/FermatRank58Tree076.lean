import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets03
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryChildSieveSets24
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets01
import BinaryRank56Sets14
import FermatRank58Context
import FermatRank58Tree072
import FermatRank58Tree075

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1237 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s5 FermatWindowSuccessorSieve.s969) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1238 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1239 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1229 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s5 FermatWindowSuccessorSieve.s972) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1230 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1237 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1242 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s34 FermatWindowSuccessorSieve.s1102) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s34 FermatWindowSuccessorSieve.s1102 h 16636960663 33 1003627699933459976799372983267181913939145045006627703536451131516627980386304 501813850044385663313523201285170491243681422615914640505620698815215414224887 [213247223333,338113301589,897621926278]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1243 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1134) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1134 h 16636960663 34 30628286741133422143535552467870541807224885406696402085462986191303344128 15314143375944307134433301848996380705130324644500488142626381277446160047 [96824095509,113384478351,138565332029,181466038961]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1241 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1242 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1243 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1244 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set75 FermatWindowSuccessorSieve.s1136) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1240 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set75 FermatWindowSuccessorSieve.s1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1241 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1244 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1228 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set567) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1229 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1240 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1188 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1189 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1174 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n1175 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1188 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1249 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s25 FermatWindowSuccessorSieve.s993) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1251 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s33 FermatWindowSuccessorSieve.s683) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1253 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s79 FermatWindowSuccessorSieve.s985) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1255 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s123 FermatWindowSuccessorSieve.s983) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1257 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s157 FermatWindowSuccessorSieve.s671) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1258 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s979) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s979 h 404616347647 33 14954761748727119435890123830851810344673687467860686155645268392935424 7477380874479786216218196276309459955142597849650058209314872962062613 [2123040550339,2447930313294,2924310208196]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1258
