import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import FermatRank60Context
import FermatRank60Tree072
import FermatRank60Tree073

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2396 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra68 FermatNineWindowBoxes.extra131) : False:=by
  exact c.finish FermatNineWindowBoxes.extra68 FermatNineWindowBoxes.extra131 h 4398113619967 33 8827867905705126959654804112662281304088572976174155976905925501774359576179136154352746496 4413933952926764623239061152483624631778614911257581814948394916041919145044638792192388627 [1963040106248]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2394 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra68 FermatNineWindowBoxes.extra137) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2395 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2396 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2397 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra46 FermatNineWindowBoxes.extra130) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2393 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra46 FermatNineWindowBoxes.extra170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2394 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2398 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra24 FermatNineWindowBoxes.extra168) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2392 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra24 FermatNineWindowBoxes.extra170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2393 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2398 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2399 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set141 FermatNineWindowBoxes.extra169) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2391 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set141 FermatNineWindowBoxes.extra170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n2392 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2399 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2375 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set141 FermatRank56Midwindow.set416) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2376 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2391 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2400 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set490) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2374 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set492) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2375 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2400 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2352 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2353 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2374 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2336 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set496) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n2337 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2352 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2406 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra31 FermatNineWindowBoxes.extra140) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2408 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra42 FermatNineWindowBoxes.extra139) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2410 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra55 FermatNineWindowBoxes.extra132) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2412 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra73 FermatNineWindowBoxes.extra109) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2413 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra108) : False:=by
  exact c.finish FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra108 h 4398113619967 34 1003612386023761127905209390594595936828292562515134247508504529579836295872512 501806193012696471307349353131365302491633620418267061838942682177776084030119 [20910965519818,23595513249407,27322386404258,32844878284197]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2411 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra109) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2412 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2413 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2409 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2410 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2411 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2407 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra139) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2408 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2409 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2405 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra140) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n2406 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2407 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2416 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra49 FermatNineWindowBoxes.extra159) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2418 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra59 FermatNineWindowBoxes.extra133) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2420 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra76 FermatNineWindowBoxes.extra123) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2421 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra121) : False:=by
  exact c.finish FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra121 h 4398113619967 34 62725774126485070494075586912162246051768285157195890469281533098739768492032 31362887063888801810696656454770430503839196374635820041394512589589957488859 [1649997416136]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2419 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra123) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2420 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2421 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2417 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra157) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2418 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2419 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2415 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra159) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2416 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2417 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2424 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra64 FermatNineWindowBoxes.extra135) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2426 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra80 FermatNineWindowBoxes.extra124) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2427 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra122) : False:=by
  exact c.finish FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra122 h 4398113619967 34 134704629642934749264944553638703173451603578203247315310520036055191001748678285197312 67352314822983236319235901759919249727376796587172048108804388155591937123168341763513 [1510677869872]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2427
