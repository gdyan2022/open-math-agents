import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets14
import BinaryRank56Sets16
import BinaryRank56Tree048
import BinaryRank56Tree050

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n602 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set50 set644) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n603 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n626 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n570 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set50 set645) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n571 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n602 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n631 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set45 set648) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n569 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set45 set649) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n570 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n631 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n632 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set39 set647) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n568 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set39 set650) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n569 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n632 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set31 set646) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n567 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set31 set650) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n568 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n633 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n640 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set73 set561) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n642 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set84 set598) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n645 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set112 set427) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n647 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set131 set591) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
