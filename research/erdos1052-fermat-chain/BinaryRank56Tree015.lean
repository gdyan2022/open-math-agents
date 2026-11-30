import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets12
import BinaryRank56Sets13
import BinaryRank56Sets15
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Sets25

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n203 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set117 set1011) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set164 set525) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n208 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set190 set931) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n210 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set203 set930) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n212 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set217 set905) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n214 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set229 set863) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n216 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set241 set918) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n218 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set278 set539) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n220 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set293 set618) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n222 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set302 set507) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n225 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set319 set851) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set309 set854) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
