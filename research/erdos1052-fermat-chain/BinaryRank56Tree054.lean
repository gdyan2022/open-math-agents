import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets14
import BinaryRank56Tree053

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set109 set425) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n665 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n666 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n662 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set109 set426) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n663 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n664 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n675 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set154 set578) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n677 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set174 set572) : False := by
  exact c.close set174 set572 h 17180131327 32 59819959761128492826533877288973089267509732396312609166413815592517632 29909979882479198469620827221251374907319219384898069873321437607684849 [499813743672,5329137002627] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n678 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set119 set584) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n676 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set119 set587) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12644257663∈X
  · exact n677 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n678 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n674 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set119 set590) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n675 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n676 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n680 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set139 set576) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n681 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set585) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n679 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set588) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n680 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n681 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n673 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set590) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n674 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n679 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n661 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set59 set593) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3741361951∈X
  · exact n662 c (admitChoice h (req 3741361951 hp) (kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n673 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
