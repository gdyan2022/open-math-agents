import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets04
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets23
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash11
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Tree092

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3011 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab30 lab596) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3013 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab74 lab595) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3014 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab10 lab573) : False:=by
  exact c.finish lab10 lab573 h 1219767446077951 33 15681682811460312137490202863549717405299141328228557867757048929947312193536 7840841405730239336727334672327850961268862386190722684334678841687323778433 [3107410068666295,3265323462425033,3452069854450530]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3012 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab10 lab595) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:83420448834847∈X
  · exact n3013 c (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3014 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3010 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab10 lab596) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n3011 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3012 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3016 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab22 lab914) : False:=by
  exact c.finish lab22 lab914 h 83420448834847 33 33676671268116053247744259688643226160040831393074872221014219676777086950695529086976 16838335634058444737803491848819423996836820400452597755922527537987357029725121679711 [1328980056019305,2491512518549803,36209222738190952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3017 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 lab913) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s189 lab913 h 83420448834847 34 478566980330209720992743007310477215737888834479631282585359159239114752 239283490165114202533070806540448262120387057538664103402015200539438753 [870863488067968,1219771754160052,2123878766638609,10067207109328270]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3015 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 lab914) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n3016 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3017 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3009 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 lab915) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:35184094183423∈X
  · exact n3010 c (admitChoice h (req 35184094183423 hp) (FermatWindowSuccessorSieve.kill35184094183423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3015 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3007 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s926) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n3008 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3009 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3005 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s927) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n3006 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3007 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3003 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s941) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n3004 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3005 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3001 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s189 FermatWindowSuccessorSieve.s943) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n3002 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3003 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3020 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s243 FermatWindowSuccessorSieve.s955) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3022 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s277 FermatWindowSuccessorSieve.s573) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3024 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s316 FermatWindowSuccessorSieve.s935) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3026 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s328 FermatWindowSuccessorSieve.s566) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3027 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s931) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s931 h 25895446249471 34 8029021599467679814394983866137455311513160360053021628291609052133023843090432 4014510799734324062885516219887831401456752181414153403261455503577415049022043 [281920404050112,402514677431913,737875328682858,6525036143402154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3025 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n3026 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3027 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3023 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n3024 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3025 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3021 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n3022 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3023 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3019 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s195 FermatWindowSuccessorSieve.s955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n3020 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3021 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3030 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s286 FermatWindowSuccessorSieve.s673) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3032 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s319 FermatWindowSuccessorSieve.s952) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3035 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s365 FermatWindowSuccessorSieve.s608) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3037 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab12 FermatWindowSuccessorSieve.s657) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3039 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab13 lab739) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3041 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab26 lab742) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3043 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab156 lab741) : False:=by
  exact c.finish lab156 lab741 h 808176594312776 32 5304937816258309820585905631335186105910512141288053018765594858409572453412020397430074769408 2652468908129158192334188351141721076944013146837476949440970388650952193238050408138820463469 [25861651018008863,1004521603313604658654107393386188]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3044 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 lab738) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s332 lab738 h 609883723038847 33 429622256480149017954282929076202203733757751212355013444021536467831359132784587177984 214811128240076183640637785313440694844568532875532325276517644248353182991360415031389 [4232950229999333,5197906816229086,6863467396331453]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3042 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 lab741) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n3043 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3044 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3040 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 lab742) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n3041 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3042 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n3040
