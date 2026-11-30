import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Tree028
import BinaryRank56Tree029
import BinaryRank56Tree036

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n472 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set183 set946) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n464 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set183 set954) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n465 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n472 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n473 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set952) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set954) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n464 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n473 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n379 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n380 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n463 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n369 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set977) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n370 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n379 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n367 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set978) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n368 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n369 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n365 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set88 set979) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n366 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n367 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n479 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set202 set463) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n481 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set207 set461) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n484 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set312 set451) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n485 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set244 set456) : False := by
  exact c.close set244 set456 h 3236980172827 32 396572659751534873285732571735872226734430410812879497143104682271491921695267421683712 198286329875908908578684585172776968851306497938578646078248706685997010588008997853599 [44851033664928,76629668274208,313764399998164] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
