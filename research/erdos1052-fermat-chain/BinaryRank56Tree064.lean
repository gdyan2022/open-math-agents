import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Tree063

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n786 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set53 set610) : False := by
  exact c.close set53 set610 h 2079620083 35 25333965273388189585450987178913660420600214061056 12666982661979226039091633140427242041634953143041 [17533798375,22437983010,31901606782,57806225380,426312943354] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n766 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set53 set611) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n767 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n786 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n789 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set70 set563) : False := by
  exact c.close set70 set563 h 2147483647 34 222846715752514052489898641738940362883767978833290223652175872 111423358045097874774910176031890514200760857551116953575533753 [22437663672,31439111200,54795767825,261989352014] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n790 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set56 set573) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n788 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set56 set575) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n789 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n790 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n791 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set46 set574) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n787 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set46 set575) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n788 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n791 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n765 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set46 set613) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact n766 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n787 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n792 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set40 set614) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n764 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set40 set615) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n765 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n792 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n793 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set32 set612) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n763 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set32 set615) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n764 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n793 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
