import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Sets24
import FermatMiddle16Tree00
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v63 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set300 FermatRank56Midwindow.set442) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v64 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set811) : False := by
  exact exhausted (t:=404616347647) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v62 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set812) : False := by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact v63 c few miss (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v64 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v65 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set784) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v61 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set812) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact v62 c few miss (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v65 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v66 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set935) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v60 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set937) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact v61 c few miss (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v66 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v71 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set291 FermatRank56Midwindow.set535) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v73 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set301 FermatRank56Midwindow.set443) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v74 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set865) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v72 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set866) : False := by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact v73 c few miss (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v74 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v70 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set868) : False := by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact v71 c few miss (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v72 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v76 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set286 FermatRank56Midwindow.set663) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v77 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set856) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v75 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set860) : False := by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact v76 c few miss (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v77 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v69 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set873) : False := by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact v70 c few miss (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v75 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v79 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set272 FermatRank56Midwindow.set867) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v80 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set859) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v78 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set872) : False := by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact v79 c few miss (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v80 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v68 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set873) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact v69 c few miss (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v78 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v83 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set273 FermatRank56Midwindow.set934) : False := by
  exact exhausted (t:=59860992511) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v84 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set245 FermatRank56Midwindow.set959) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v82 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set245 FermatRank56Midwindow.set961) : False := by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact v83 c few miss (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v84 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v85 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set960) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v81 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set961) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact v82 c few miss (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v85 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v67 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set964) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact v68 c few miss (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v81 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v59 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set966) : False := by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact v60 c few miss (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v67 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v87 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set216 FermatRank56Midwindow.set936) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v88 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set963) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v86 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set965) : False := by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact v87 c few miss (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v88 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v58 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set966) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v59 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v86 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v48 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set985) : False := by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact v49 c few miss (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v58 c few miss (exclude h req hp (by decide +kernel))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v48
