import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets17
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatMiddle16Tree03
import FermatMiddle16Tree04
import FermatMiddle16Tree09
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v347 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set182 FermatRank56Midwindow.set969) : False := by
  exact exhausted (t:=33273350167) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v345 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set182 FermatRank56Midwindow.set972) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v346 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v347 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v348 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set971) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v344 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set972) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v345 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v348 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v178 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1009) : False := by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact v179 c few miss (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v344 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v154 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1010) : False := by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact v155 c few miss (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v178 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v152 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1011) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v153 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v154 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v150 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1012) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact v151 c few miss (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v152 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v148 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1013) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact v149 c few miss (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v150 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v146 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set57 FermatRank56Midwindow.set1014) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact v147 c few miss (admitChoice h (req 1108813087 hp) (FermatRank56Midwindow.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v148 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v351 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set76 FermatRank56Midwindow.set469) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v353 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set87 FermatRank56Midwindow.set666) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v355 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set120 FermatRank56Midwindow.set665) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v356 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set63 FermatRank56Midwindow.set664) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v354 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set63 FermatRank56Midwindow.set665) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact v355 c few miss (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v356 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v352 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set63 FermatRank56Midwindow.set666) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact v353 c few miss (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v354 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v350 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set63 FermatRank56Midwindow.set667) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact v351 c few miss (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v352 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v360 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set123 FermatRank56Midwindow.set979) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v362 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set140 FermatRank56Midwindow.set904) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v365 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set180 FermatRank56Midwindow.set688) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v367 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set193 FermatRank56Midwindow.set687) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v370 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set253 FermatRank56Midwindow.set686) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v371 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set205 FermatRank56Midwindow.set684) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v369 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set205 FermatRank56Midwindow.set686) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact v370 c few miss (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v371 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v372 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set685) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v368 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set686) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v369 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v372 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v366 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set687) : False := by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact v367 c few miss (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v368 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v364 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set688) : False := by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact v365 c few miss (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v366 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v376 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set955) : False := by
  exact exhausted (t:=34360131583) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v377 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set199 FermatRank56Midwindow.set947) : False := by
  exact exhausted (t:=34360131583) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v375 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set199 FermatRank56Midwindow.set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v376 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v377 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v378 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set175 FermatRank56Midwindow.set953) : False := by
  exact exhausted (t:=25288523647) c few h (by decide) (by decide +kernel) (by decide +kernel)

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v378
