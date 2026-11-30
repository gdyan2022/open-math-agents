import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets14
import BinaryRank56Tree051
import BinaryRank56Tree052

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n648 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set589) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n649 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n650 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n646 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set591) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n647 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n648 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n644 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set596) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3741361951∈X
  · exact n645 c (admitChoice h (req 3741361951 hp) (kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n646 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n663 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set134 set426) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n665 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set150 set420) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n668 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set198 set413) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n669 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set172 set412) : False := by
  exact c.close set172 set412 h 34360786951 32 445686630866739733096662873949164460440685971613546793331064832 222843315439959030206134507508298498125651389898728188781702489 [1082229318380,66573275043067] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n667 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set172 set413) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n668 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n669 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n671 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set189 set423) : False := by
  exact c.close set189 set423 h 34360786951 32 59819959761128492826533877288973089267509732396312609166413815592517632 29909979882073178162408112652969730337124848852100485395142620763986503 [634302616252,1452251573509] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n672 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set109 set422) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n670 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set109 set423) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n671 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n672 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n666 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set109 set424) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12644257663∈X
  · exact n667 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n670 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
