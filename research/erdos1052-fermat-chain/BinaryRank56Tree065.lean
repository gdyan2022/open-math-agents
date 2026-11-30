import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets19
import BinaryRank56Sets25
import BinaryRank56Tree060
import BinaryRank56Tree062
import BinaryRank56Tree064

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n794 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set20 set769) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n762 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set20 set770) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n763 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n794 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n736 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set20 set771) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n737 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n762 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n795 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set19 set772) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n735 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set19 set773) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33554167∈X
  · exact n736 c (admitChoice h (req 33554167 hp) (kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n795 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n796 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set16 set777) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n734 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set16 set778) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n735 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n796 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n797 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set13 set768) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n733 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set13 set778) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact n734 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n797 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n798 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set9 set780) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n732 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set9 set781) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact n733 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n798 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n18 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set9 set1026) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3086977∈X
  · exact n19 c (admitChoice h (req 3086977 hp) (kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n732 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
