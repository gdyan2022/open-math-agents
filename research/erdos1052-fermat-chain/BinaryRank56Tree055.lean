import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Tree051
import BinaryRank56Tree053
import BinaryRank56Tree054

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n643 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set596) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n644 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n661 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n641 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set598) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n642 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n643 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set600) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n640 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n641 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n686 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set115 set407) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n688 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set133 set556) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n690 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set149 set543) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n692 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set171 set550) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n694 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set178 set548) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n696 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set188 set547) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n697 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set546) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n695 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set547) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n696 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n697 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n693 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set548) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n694 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n695 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
