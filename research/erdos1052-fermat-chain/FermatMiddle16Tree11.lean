import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets11
import BinaryRank56Sets13
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Sets24
import FermatMiddle16Tree10
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v374 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set175 FermatRank56Midwindow.set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v375 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v378 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v380 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set183 FermatRank56Midwindow.set954) : False := by
  exact exhausted (t:=25288523647) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v381 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set952) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v379 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set954) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v380 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v381 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v373 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact v374 c few miss (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v379 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v363 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set977) : False := by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact v364 c few miss (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v373 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v361 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set978) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v362 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v363 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v359 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set979) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v360 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v361 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v387 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set202 FermatRank56Midwindow.set463) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v389 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set207 FermatRank56Midwindow.set461) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v390 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set458) : False := by
  exact exhausted (t:=34360786951) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v388 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set461) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v389 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v390 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v386 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set463) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v387 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v388 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v393 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set211 FermatRank56Midwindow.set462) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v394 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set459) : False := by
  exact exhausted (t:=34360786951) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v392 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set462) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v393 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v394 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v395 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set460) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v391 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set462) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v392 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v395 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v385 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set463) : False := by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact v386 c few miss (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v391 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v396 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set902) : False := by
  exact exhausted (t:=16636960663) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v384 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set903) : False := by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact v385 c few miss (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v396 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v397 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set974) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v383 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set976) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v384 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v397 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v398 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set975) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v382 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set976) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v383 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v398 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v358 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set979) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact v359 c few miss (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v382 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v404 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set197 FermatRank56Midwindow.set526) : False := by
  exact exhausted (t:=25288523647) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v405 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set167 FermatRank56Midwindow.set524) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v403 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set167 FermatRank56Midwindow.set526) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v404 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v405 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v406 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set156 FermatRank56Midwindow.set923) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v402 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set156 FermatRank56Midwindow.set927) : False := by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact v403 c few miss (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v406 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v407 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set122 FermatRank56Midwindow.set998) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v407
