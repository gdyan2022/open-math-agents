import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Tree031
import BinaryRank56Tree033

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set280 set536) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set213 set939) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set213 set948) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n439 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n440 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set213 set951) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n403 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n438 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n382 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set213 set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n383 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n402 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n444 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set287 set530) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set299 set419) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n447 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set261 set813) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n445 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set261 set814) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n446 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n447 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n443 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set261 set844) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n444 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n445 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set233 set843) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set233 set844) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n443 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n448 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
