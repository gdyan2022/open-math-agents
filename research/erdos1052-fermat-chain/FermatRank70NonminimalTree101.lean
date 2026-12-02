import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets33
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets23
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank70NonminimalTree052
import FermatRank70NonminimalTree064
import FermatRank70NonminimalTree071
import FermatRank70NonminimalTree100
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3276 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821 h 51791682765247 45 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665933051854815978376097970793484516906056402436192373703045537773567456565235264511464937 [322080904419482,365423226730466,425320583798441,513497089432090,656168291946591,926443818774956,1634005330359146]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3278 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004 h 51791489393023 45 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271683530551266093514129389521377141799614139691113790814197570375563958436377882397 [322080617510460,365423067797191,425320666763026,513497665829818,656170013140729,926448882574878,1634026422148014]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3279 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321) : False:=by
  exact _c.finish FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321 h 45114726186247 46 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [266908528444517,299644469745264,343717065839613,406248466967629,501906996334796,666502690810104,1016533430698863,2269591676022121]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3277 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1322) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649354287367∈X
  · exact n3278 _c _card _cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3279 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3275 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1323) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649237372927∈X
  · exact n3276 _c _card _cover (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3277 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3269 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set835) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:25895446249471∈X
  · exact n3270 _c _card _cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3275 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2315 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set836) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n2316 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3269 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2103 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set892) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6473935649833∈X
  · exact n2104 _c _card _cover (admitChoice h (req 6473935649833 hp) (FermatRank56Midwindow.kill6473935649833 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2315 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1731 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set893) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6473861562367∈X
  · exact n1732 _c _card _cover (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2103 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1729 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set894) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n1730 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1731 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1727 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set895) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398180729727∈X
  · exact n1728 _c _card _cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1729 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1725 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set896) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n1726 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1727 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1723 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set897) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:3236980172827∈X
  · exact n1724 _c _card _cover (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1725 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1721 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set898) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:404616347647∈X
  · exact n1722 _c _card _cover (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1723 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1719 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set940) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:325865498407∈X
  · exact n1720 _c _card _cover (admitChoice h (req 325865498407 hp) (FermatRank56Midwindow.kill325865498407 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1721 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1717 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set941) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:119723583487∈X
  · exact n1718 _c _card _cover (admitChoice h (req 119723583487 hp) (FermatRank56Midwindow.kill119723583487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1719 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1715 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set942) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:88114671487∈X
  · exact n1716 _c _card _cover (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1717 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1713 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set951) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:59860992511∈X
  · exact n1714 _c _card _cover (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3281 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set280 FermatRank56Midwindow.set536) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3282 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set939) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3280 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set948) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:59860992511∈X
  · exact n3281 _c _card _cover (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3282 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1712 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set951) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360786951∈X
  · exact n1713 _c _card _cover (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3280 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set955) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360131583∈X
  · exact n773 _c _card _cover (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1712 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3286 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set287 FermatRank56Midwindow.set530) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3288 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set299 FermatRank56Midwindow.set419) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3289 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set261 FermatRank56Midwindow.set813) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3287 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set261 FermatRank56Midwindow.set814) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:88114671487∈X
  · exact n3288 _c _card _cover (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3289 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3285 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set261 FermatRank56Midwindow.set844) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:59860992511∈X
  · exact n3286 _c _card _cover (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3287 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3290 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set233 FermatRank56Midwindow.set843) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3284 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set233 FermatRank56Midwindow.set844) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360786951∈X
  · exact n3285 _c _card _cover (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3290 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3293 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set284 FermatRank56Midwindow.set537) : False:=by
  exact _c.finish FermatRank56Midwindow.set284 FermatRank56Midwindow.set537 h 325865498407 46 415836573271625431290460317140513956020282102448525931596328135317511913283536731959419994112 207918286640597040853460119174457963119059727544139351038373181591886643926414613945831526213 [1999078400652,2256560667397,2607700747328,3114959922554,3912217227100,5347698614736,8699247907474,25501065356029]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3294 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set251 FermatRank56Midwindow.set938) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n3294
