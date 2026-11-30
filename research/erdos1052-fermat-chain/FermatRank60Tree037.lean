import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets14
import BinaryChildSieveSets25
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets20
import FermatRank60Case1264
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1227 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set363 FermatRank56Midwindow.set480) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1229 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set364 FermatRank56Midwindow.set506) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1231 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set365 FermatRank56Midwindow.set816) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1234 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab15 FermatWindowSuccessorSieve.s571) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1236 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab35 lab644) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1238 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab93 lab643) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1240 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab334 lab639) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1242 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab577 lab577) : False:=by
  exact c.finish lab577 lab577 h 3000000000000001 33 132965705964673488428330650389129119374757899325365774581259663052369002848506022999780637327761076475138834169856 66482852982336793603967061522681679156553647309876357752163028551306413131956142235496449644026342956306848256523 [44420792780858450,78132247136540217,406671115233414033]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1243 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatWindowSuccessorSieve.s415) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s415 FermatWindowSuccessorSieve.s415 h 3000000000000001 34 109009062663716977060206429376482890486980831464266381812387842704673842995799453062770194936496128 54504531331858573705628600489600395614910357979252448779750694311017107403371419125655403129821173 [21756884467566896,26842571452980708,35712010687950070,55089198228004814]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1241 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 lab577) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1242 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1243 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1239 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 lab639) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1240 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1241 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1237 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 lab643) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1238 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1239 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1235 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 lab644) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1236 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1237 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1233 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatWindowSuccessorSieve.s571) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1234 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1235 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1246 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s458 FermatWindowSuccessorSieve.s1006) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1248 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab39 FermatWindowSuccessorSieve.s1005) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1250 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab97 lab931) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1252 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab198 lab645) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1254 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab292 lab926) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1256 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab335 lab938) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1258 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab415 lab929) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1261 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab779 lab935) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1263 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab922 lab922) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1264 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab526 lab526) : False:=by
  exact c.completeState row1264 (by simpa only [row1264_eq] using h) (close1264)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1262 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab526 lab922) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n1263 c (admitChoice h (req 1334745081479167 hp) (kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1264 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1260 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab526 lab935) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1261 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1262 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1267 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab923 lab923) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1268 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab579 lab579) : False:=by
  exact c.finish lab579 lab579 h 3000000000000001 33 531862823858693953713322601556516477499031597301463098325038652209476011394024091999122549311044305900555336679424 265931411929347174506887858603881143018005607689361917012810991936780308670880782299092933820543882578596435033107 [44400336627496754,78067007248002082,404853321164439022]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1266 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab579 lab923) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n1267 c (admitChoice h (req 1334745081479167 hp) (kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1268 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1270 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab918 lab918) : False:=by
  exact c.finish lab918 lab918 h 3000000000000001 33 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729361622842990982430074934574842014960412566106233149874681814472701916511784257598976052119 [40547550095051806,66593698218891108,210608392053416514]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1271 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatWindowSuccessorSieve.s420) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s420 FermatWindowSuccessorSieve.s420 h 3000000000000001 34 436036250654867908240825717505931561947923325857065527249551370818695371983197812251080779745984512 218018125327434294897134865724523183495350720331255530992642422136237958938722895841131134243134957 [21752120325229021,26835100452812279,35698374966703202,55055711518059695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1269 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s420 lab918) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n1270 c (admitChoice h (req 1334745081479167 hp) (kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1271 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1269
