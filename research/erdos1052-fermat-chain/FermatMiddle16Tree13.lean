import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25
import FermatMiddle16Tree00
import FermatMiddle16Tree12
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v431 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set774) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v427 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set775) : False := by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact v428 c few miss (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v431 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v423 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set779) : False := by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact v424 c few miss (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v427 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v433 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set26 FermatRank56Midwindow.set675) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v434 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1018) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v432 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1022) : False := by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact v433 c few miss (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v434 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v422 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1023) : False := by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact v423 c few miss (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v432 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v24 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1024) : False := by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact v25 c few miss (admitChoice h (req 67108351 hp) (FermatRank56Midwindow.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v422 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v22 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1025) : False := by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact v23 c few miss (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v24 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v444 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set72 FermatRank56Midwindow.set497) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v446 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set83 FermatRank56Midwindow.set643) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v449 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set130 FermatRank56Midwindow.set632) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v451 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set146 FermatRank56Midwindow.set622) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v453 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set168 FermatRank56Midwindow.set625) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v454 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set629) : False := by
  exact exhausted (t:=17180131327) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v452 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set630) : False := by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact v453 c few miss (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v454 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v450 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set631) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v451 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v452 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v448 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set632) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v449 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v450 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v457 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set153 FermatRank56Midwindow.set624) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v458 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set118 FermatRank56Midwindow.set636) : False := by
  exact exhausted (t:=12644257663) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v456 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set118 FermatRank56Midwindow.set638) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v457 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v458 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v460 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set138 FermatRank56Midwindow.set623) : False := by
  exact exhausted (t:=12644257663) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v461 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set635) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v459 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set637) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v460 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v461 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v455 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set638) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v456 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v459 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v447 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set641) : False := by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact v448 c few miss (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v455 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v445 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set643) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact v446 c few miss (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v447 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v443 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set58 FermatRank56Midwindow.set645) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact v444 c few miss (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v445 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v464 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set496) : False := by
  exact exhausted (t:=3161065447) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v465 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set495) : False := by
  exact exhausted (t:=3161065447) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v463 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set496) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact v464 c few miss (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v465 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v467 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set80 FermatRank56Midwindow.set642) : False := by
  exact exhausted (t:=3161065447) c few h (by decide) (by decide +kernel) (by decide +kernel)

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v467
