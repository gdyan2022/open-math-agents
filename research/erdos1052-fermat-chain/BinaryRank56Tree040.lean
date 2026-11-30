import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets22
import BinaryRank56Sets24
import BinaryRank56Tree037
import BinaryRank56Tree039

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n507 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set179 set900) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n503 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set179 set902) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n504 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n507 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n508 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set155 set901) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n502 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set155 set902) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n503 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n508 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n476 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set155 set903) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n477 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n502 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n509 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set121 set974) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n475 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set121 set976) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n476 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n509 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n510 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set67 set975) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n474 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set67 set976) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n475 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n510 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n364 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set67 set979) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n365 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n474 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n518 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set228 set410) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n520 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set254 set522) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
