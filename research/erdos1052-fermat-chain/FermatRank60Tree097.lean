import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryChildSieveSets24
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryChildSieveSets29
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets01
import BinaryRank56Sets14
import FermatRank60Context
import FermatRank60Tree092
import FermatRank60Tree096

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3122 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s34 FermatWindowSuccessorSieve.s1102) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n3123 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3129 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1134) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1134 h 16636960663 36 30628286741133422143535552467870541807224885406696402085462986191303344128 15314143375944307134433301848996380705130324644500488142626381277446160047 [102519630539,120256264918,147225665281,193173525346,289007604203,612447328129]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3121 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s12 FermatWindowSuccessorSieve.s1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n3122 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3129 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3130 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set75 FermatWindowSuccessorSieve.s1136) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3120 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set75 FermatWindowSuccessorSieve.s1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n3121 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3130 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3094 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set567) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n3095 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3120 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2986 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n2987 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3094 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2936 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set75 FermatRank56Midwindow.set570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n2937 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2986 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3135 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s25 FermatWindowSuccessorSieve.s993) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3137 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s33 FermatWindowSuccessorSieve.s683) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3139 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s79 FermatWindowSuccessorSieve.s985) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3141 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s123 FermatWindowSuccessorSieve.s983) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3143 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s157 FermatWindowSuccessorSieve.s671) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3144 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s979) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s979 h 404616347647 35 14954761748727119435890123830851810344673687467860686155645268392935424 7477380874479786216218196276309459955142597849650058209314872962062613 [2251709674602,2600925957875,3112975382918,3936371731670,5479126136676]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3142 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s981) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n3143 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3144 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3140 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s983) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n3141 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3142 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3138 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s985) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n3139 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3140 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3136 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s990) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n3137 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3138 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3134 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s10 FermatWindowSuccessorSieve.s993) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n3135 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3136 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3147 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s38 FermatWindowSuccessorSieve.s1150) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3149 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s82 FermatWindowSuccessorSieve.s1166) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3152 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s163 FermatWindowSuccessorSieve.s1104) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3153 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s125 FermatWindowSuccessorSieve.s1162) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s125 FermatWindowSuccessorSieve.s1162 h 239447164927 34 68969822757101677051380243842341327175763622693017338308637121898039474075024443570126848 34484911379271437211074864408223477143475252513777702376262365571310787060953058800269083 [1627101201647,1973711280807,2551125344956,3704944278492]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3151 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s125 FermatWindowSuccessorSieve.s1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n3152 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3153 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3154 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1163) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3150 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n3151 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3154 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3148 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1166) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n3149 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3150 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3146 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s16 FermatWindowSuccessorSieve.s1170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n3147 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3158 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s140 FermatWindowSuccessorSieve.s1149) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3159 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s88 FermatWindowSuccessorSieve.s1147) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s88 FermatWindowSuccessorSieve.s1147 h 239447164927 34 263090965321812837113583210488029757263915925507967352178869411402176605945203785728 131545482664618240179938650778260093055628140289532520801799533360864062776676594981 [1204946483070,1372670226133,1610918198983,1976012376396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3157 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s88 FermatWindowSuccessorSieve.s1149) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n3158 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3159 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3160 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s28 FermatWindowSuccessorSieve.s1148) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n3160
