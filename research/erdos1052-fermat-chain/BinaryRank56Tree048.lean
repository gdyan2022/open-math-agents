import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Tree046
import BinaryRank56Tree047

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n594 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set118 set638) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n595 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n596 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n600 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set138 set623) : False := by
  exact c.close set138 set623 h 12644257663 33 934672609295444964743132739428238146542105466741292884727829274558464 467336304731580395787944870829916450770065598046320502181691621201139 [183907486220,318881485215,1457898867455] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n601 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set635) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n599 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set637) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n600 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n601 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n593 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set638) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n594 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n599 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n575 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set641) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n576 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n593 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n573 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set643) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n574 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n571 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set58 set645) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n572 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n573 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n606 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set132 set489) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n608 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set148 set414) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n610 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set170 set482) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n612 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set177 set485) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
