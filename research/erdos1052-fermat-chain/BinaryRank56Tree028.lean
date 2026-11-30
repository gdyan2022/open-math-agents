import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets17
import BinaryRank56Sets22
import BinaryRank56Sets24

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n357 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set76 set469) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n359 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set87 set666) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n361 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set120 set665) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n362 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set63 set664) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n360 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set63 set665) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n361 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n362 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n358 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set63 set666) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n359 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n360 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n356 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set63 set667) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n357 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n358 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n366 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set123 set979) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n368 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set140 set904) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n371 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set180 set688) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n373 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set193 set687) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n376 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set253 set686) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
