import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets12
import BinaryRank56Sets15
import FermatRank60Context
import FermatRank60Tree074

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2425 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra124) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2426 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2427 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2423 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra158) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2424 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2425 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2428 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra156) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2422 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra158) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2423 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2428 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2414 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra159) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n2415 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2422 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2404 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra160) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2405 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2414 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2429 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra4 FermatNineWindowBoxes.extra191) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2403 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra4 FermatRank56Midwindow.set488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2404 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2429 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2430 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set97 FermatNineWindowBoxes.extra192) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2402 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set97 FermatRank56Midwindow.set488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2403 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2430 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2431 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set493) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2401 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set495) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n2402 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2431 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2335 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set496) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n2336 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2401 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2438 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra43 FermatNineWindowBoxes.extra231) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2440 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra56 FermatNineWindowBoxes.extra228) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2442 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra74 FermatNineWindowBoxes.extra214) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2443 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra213) : False:=by
  exact c.finish FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra213 h 4398113619967 34 8221467216672607693495558464371041440354300859671897359694898371174415810546368512 4110733608405453432322004251962104310313926218792005701837906401102823309102996343 [2021197112392]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2441 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra214) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2442 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2443 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2439 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra230) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2440 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2441 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2437 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2438 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2439 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2447 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra90 FermatNineWindowBoxes.extra236) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2448 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra65 FermatNineWindowBoxes.extra235) : False:=by
  exact c.finish FermatNineWindowBoxes.extra65 FermatNineWindowBoxes.extra235 h 1567295250757 33 144635787767072800106984310581858816886187179641637371525626683421071107296118966752915398590464 72317893884158241968896305835677994739683986262955454981515487398798838086156645869267319873629 [3837776835333,4019753898955,4233443272847]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2446 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra65 FermatNineWindowBoxes.extra236) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2447 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2448 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2449 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra38 FermatNineWindowBoxes.extra217) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2445 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra38 FermatNineWindowBoxes.extra238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2446 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2449 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2450 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra237) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2444 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2445 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2450 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2436 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2437 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2444 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2451 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra6 FermatNineWindowBoxes.extra243) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2435 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra6 FermatRank56Midwindow.set633) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2436 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2451 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2452 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set101 FermatNineWindowBoxes.extra244) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2434 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set101 FermatRank56Midwindow.set633) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2435 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2452 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2434
