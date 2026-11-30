import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryChildSieveSets18
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets14
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets07
import FermatRank60Tree077
import FermatRank60Tree079

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2592 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s306 FermatWindowSuccessorSieve.s654) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n2593 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2594 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2595 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s697) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2591 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s700) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n2592 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2595 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2585 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s236 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n2586 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2591 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2599 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab7 FermatWindowSuccessorSieve.s555) : False:=by
  exact c.finish lab7 FermatWindowSuccessorSieve.s555 h 54222108086261 32 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978512116280232153734599882985745652028597815322336518722526702704698813 [1735107458760380,758677776413352767263036657472]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2600 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s309 lab589) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s309 lab589 h 50153464778743 33 24204504920978065720782615727657489768187766349566168554746459695835446950288687104 12102252460490416661098218325905453860033170421971186393274952976763153550093062317 [288606826981499,338970096756557,416304047546201]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2598 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s309 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n2599 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2600 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2601 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s550) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2597 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s275 FermatWindowSuccessorSieve.s555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n2598 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2601 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2602 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s581) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2596 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s585) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n2597 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2602 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2584 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2585 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2596 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2560 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2561 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2584 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2520 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatWindowSuccessorSieve.s706) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2521 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2560 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2518 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s128 FermatRank56Midwindow.set412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2519 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2520 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2603 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set172 FermatWindowSuccessorSieve.s707) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2517 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set172 FermatRank56Midwindow.set412) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2518 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2603 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2515 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set172 FermatRank56Midwindow.set413) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2516 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2517 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2607 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s165 FermatWindowSuccessorSieve.s627) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2608 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s136 FermatWindowSuccessorSieve.s751) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s136 FermatWindowSuccessorSieve.s751 h 1567295250757 35 2055460892829348953109390850136915659182179650456229993958387431443913998455537664 1027730446436612579029970835982700301565868337295101687506182642331129083022522353 [1639638873317,1641867866398,1644238581975,1646764980224,1649462917069]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2606 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s136 FermatRank56Midwindow.set423) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2607 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2608 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2609 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set189 FermatWindowSuccessorSieve.s753) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2605 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set189 FermatRank56Midwindow.set423) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2606 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2609 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2610 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set109 FermatRank56Midwindow.set422) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2604 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set109 FermatRank56Midwindow.set423) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2605 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2610 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2514 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set109 FermatRank56Midwindow.set424) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2515 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2604 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2512 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set109 FermatRank56Midwindow.set425) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2513 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2514 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2510 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set109 FermatRank56Midwindow.set426) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2511 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2512 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2613 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set154 FermatRank56Midwindow.set578) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2617 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s144 FermatRank56Midwindow.set572) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2619 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s160 FermatWindowSuccessorSieve.s1081) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2620 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s96 FermatWindowSuccessorSieve.s1152) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2620
