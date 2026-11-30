import BinaryChildSieveClash00
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets10
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets17
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets14
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank60Tree076

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2477 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set583) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2478 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2479 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2497 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s204 FermatWindowSuccessorSieve.s630) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2499 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s219 FermatWindowSuccessorSieve.s629) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2501 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s237 FermatWindowSuccessorSieve.s628) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2503 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab0 FermatWindowSuccessorSieve.s549) : False:=by
  exact c.finish lab0 FermatWindowSuccessorSieve.s549 h 28253716880296 32 2007255399866919953598745966534363827878290090013255407072902263033255960772608 1003627699933495498769957794891549486117858352278653866282822977839397170797593 [904118940169494,86269385859954771553204747633]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2504 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s183 lab588) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2502 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s183 FermatWindowSuccessorSieve.s549) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7662309277663∈X
  · exact n2503 c (admitChoice h (req 7662309277663 hp) (FermatWindowSuccessorSieve.kill7662309277663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2504 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2500 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s183 FermatWindowSuccessorSieve.s628) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2501 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2502 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2498 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s183 FermatWindowSuccessorSieve.s629) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2499 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2496 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s183 FermatWindowSuccessorSieve.s630) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2497 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2498 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2505 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s174 FermatWindowSuccessorSieve.s624) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s174 FermatWindowSuccessorSieve.s624 h 4398113619967 34 1960210351432539017186275357943714675662392666028569733469631116243414024192 980105175717208593196710228841404822852819878248473830048963829981201484153 [35485169118535,45157441890028,63566937145499,112304132419150]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2495 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s174 FermatWindowSuccessorSieve.s630) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1262237019103∈X
  · exact n2496 c (admitChoice h (req 1262237019103 hp) (FermatRank56Midwindow.kill1262237019103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2505 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2506 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1080) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1080 h 1262237019103 35 957133960660419441985486014620954431475777668959262565170718318478229504 478566980332666891291384620252906251698786738657523650796419277241220879 [6816720974082,7830151686931,9295918787394,11603869758251,15772417348945]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2494 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1082) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:239447164927∈X
  · exact n2495 c (admitChoice h (req 239447164927 hp) (FermatRank56Midwindow.kill239447164927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2506 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2507 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s121 FermatWindowSuccessorSieve.s1157) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s121 FermatWindowSuccessorSieve.s1157 h 239447164927 36 29910436270638107562046437956904825983618052154976955161584947452444672 14955218135774982283483329380417636954103665389120519669652554657872523 [1180860266429,1330294573409,1536120824863,1837683648156,2322020355613,3227547642866]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2493 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s121 FermatRank56Midwindow.set582) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2494 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2507 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2508 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatWindowSuccessorSieve.s1158) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2492 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set582) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2493 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2508 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2476 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set583) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2477 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2492 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2474 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set586) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2475 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2476 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2472 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set589) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2473 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2474 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2470 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set591) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2471 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2472 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2468 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set96 FermatRank56Midwindow.set596) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n2469 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2470 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2511 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set134 FermatRank56Midwindow.set426) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2513 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set150 FermatRank56Midwindow.set420) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2516 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set198 FermatRank56Midwindow.set413) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2519 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s164 FermatWindowSuccessorSieve.s626) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2523 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s265 FermatWindowSuccessorSieve.s706) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2525 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s283 FermatWindowSuccessorSieve.s558) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2527 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s305 FermatWindowSuccessorSieve.s563) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2529 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s330 FermatWindowSuccessorSieve.s574) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2531 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s427 FermatWindowSuccessorSieve.s577) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2531
