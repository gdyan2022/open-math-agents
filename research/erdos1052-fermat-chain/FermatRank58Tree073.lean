import BinaryChildSieveClash00
import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets14
import BinaryChildSieveSets16
import BinaryChildSieveSets23
import BinaryChildSieveSets24
import BinaryRank56Clash07
import BinaryRank56Clash08
import FermatRank58Context

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1191 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s23 FermatWindowSuccessorSieve.s973) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1193 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s31 FermatWindowSuccessorSieve.s666) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1195 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s61 FermatWindowSuccessorSieve.s966) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1197 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s78 FermatWindowSuccessorSieve.s963) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1199 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s122 FermatWindowSuccessorSieve.s960) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1201 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s175 FermatWindowSuccessorSieve.s942) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1203 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s943) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s943 h 25613632001999 32 478566980330209720992743007310477215737888834479631282585359159239114752 239283490165114202533070806540448262120387057538664103402015200539438753 [819636224063970,22017949843258596499714903027]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1205 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s955) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s955 h 8291776589709 32 8029021599467679814394983866137455311513160360053021628291609052133023843090432 4014510799734324062885516219887831401456752181414153403261455503577415049022043 [265336850870693,2608563164842164835287132490]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1207 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s954) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s954 h 7241362924372 32 8698277418889708194273714638479003651260183730098558635743871847884714418372608 4349138709445454693841492493348489709860219393025176591813206801626952606989989 [231723613579920,3291474925647634517104153864]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1209 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s273 FermatWindowSuccessorSieve.s572) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s273 FermatWindowSuccessorSieve.s572 h 6473861562367 32 3651120590889190235994499346250798905487654565204627024317249486848 1825560295444880219631220926312430230168572287621506914303100439597 [204902120835008]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1210 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s936) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s936 h 6473861562367 33 1825560295444595117997249673125399452743827282602313512158624743424 912780147722615180587436147419769658957015435212820834906825029029 [94835319562426,165370994102762,794118473931370]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1208 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s938) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n1209 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1210 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1206 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s954) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n1207 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1208 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1204 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n1205 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1206 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1202 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s956) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n1203 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1200 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s957) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n1201 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1202 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1200
