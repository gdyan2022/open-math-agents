import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Tree060

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n752 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set74 set502) : False := by
  exact c.close set74 set502 h 4295032831 33 1869373742535265400829183665280409039609679137384769036450431737266176 934686871813379044746262417501763911963289228945955562820207930057077 [56518320443,91153969135,262206810266] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n750 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set74 set504) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n751 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n752 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n742 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set74 set505) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n743 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n750 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n755 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set103 set651) : False := by
  exact c.close set103 set651 h 4295032831 32 122509408245572562418811894422338030343566847736714740987046038674926993408 61254704140104713997491000357905260899739431166377180464133673851343439903 [113182904970,621228567522] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n756 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set85 set652) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n754 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set85 set654) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n755 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n756 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n757 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set60 set653) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n753 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set60 set654) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n754 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n757 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n741 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set60 set656) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n742 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n753 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n758 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set52 set655) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n740 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set52 set656) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n741 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n758 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n759 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set44 set627) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
