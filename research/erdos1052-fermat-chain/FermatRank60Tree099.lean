import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets16
import BinaryChildSieveSets24
import BinaryChildSieveSets28
import BinaryChildSieveSets29
import BinaryNineWindowSets00
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import FermatRank60Context
import FermatRank60Tree098

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3193 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s72 FermatWindowSuccessorSieve.s668) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3195 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s93 FermatWindowSuccessorSieve.s664) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3196 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s46 FermatWindowSuccessorSieve.s661) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3194 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s46 FermatWindowSuccessorSieve.s664) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n3195 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3196 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3192 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s46 FermatWindowSuccessorSieve.s668) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n3193 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3194 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3197 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s26 FermatWindowSuccessorSieve.s968) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s26 FermatWindowSuccessorSieve.s968 h 16636960663 34 15681443531621267623518896728040561512942071289298972617320383274684942123008 7840721767638838892184448996282536839326924052392452416221299502408544537179 [145817634440,190684402411,283301938170,586603935062]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3191 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s26 FermatWindowSuccessorSieve.s974) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n3192 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3198 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s11 FermatWindowSuccessorSieve.s971) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3190 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s11 FermatWindowSuccessorSieve.s974) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n3191 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3198 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3199 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s3 FermatWindowSuccessorSieve.s1140) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3189 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s3 FermatWindowSuccessorSieve.s1143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n3190 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3199 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3200 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s1 FermatWindowSuccessorSieve.s1141) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3188 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s1 FermatWindowSuccessorSieve.s1143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n3189 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3201 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s0 FermatWindowSuccessorSieve.s1142) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3187 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s0 FermatWindowSuccessorSieve.s1143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n3188 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3201 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3202 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set53 FermatWindowSuccessorSieve.s1172) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3186 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set610) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n3187 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3202 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2934 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set611) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n2935 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3211 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra28 FermatNineWindowBoxes.extra112) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3213 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra39 FermatNineWindowBoxes.extra111) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3214 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra16 FermatNineWindowBoxes.extra110) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3212 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra16 FermatNineWindowBoxes.extra111) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n3213 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3214 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3210 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra16 FermatNineWindowBoxes.extra112) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n3211 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3212 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3215 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra8 FermatNineWindowBoxes.extra113) : False:=by
  exact c.finish FermatNineWindowBoxes.extra8 FermatNineWindowBoxes.extra113 h 16636960663 34 526189959542713864316189662651184271295326477356434825431718890840589850580774551552 263094979832707925138486244054422981934779638638147522852900721349265932780653434157 [145804148877,190660643292,283247858471,586364648055]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3209 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra8 FermatNineWindowBoxes.extra115) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n3210 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3215 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3216 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra2 FermatNineWindowBoxes.extra114) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3208 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra2 FermatNineWindowBoxes.extra115) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n3209 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3216 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3217 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra1 FermatNineWindowBoxes.extra225) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3207 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra1 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n3208 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3218 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra0 FermatNineWindowBoxes.extra226) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3206 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra0 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n3207 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3218 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3219 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set70 FermatNineWindowBoxes.extra227) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n3219
