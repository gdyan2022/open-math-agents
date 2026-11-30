import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets10
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Tree055
import BinaryRank56Tree057

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n719 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set114 set428) : False := by
  exact c.close set114 set428 h 4295032831 32 55709978791527410371665811120306929824833292330411452018982912 27854989402949008951383131905713446728992514882416317889031003 [124053163231,1233740932413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n720 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set102 set592) : False := by
  exact c.close set102 set592 h 4295032831 33 1740936837235231574114556597509591557026040385325357875593216 870468419074817370954463785040320509865909209196508898314333 [62828867705,109435689788,520290610861] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n718 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set102 set597) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3741361951∈X
  · exact n719 c (admitChoice h (req 3741361951 hp) (kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n720 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n721 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set81 set594) : False := by
  exact c.close set81 set594 h 3741361951 34 217617104654403946764319574688698944628255048165669734449152 108808552418773651787442501987616093898247779394050304547759 [40399945121,57460961453,104227530617,780104542499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n717 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set81 set597) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n718 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n721 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n722 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set51 set595) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n716 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set51 set597) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n717 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n722 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n682 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set51 set599) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n683 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n716 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n638 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set51 set600) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n639 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n682 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n723 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set47 set601) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n637 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set47 set603) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n638 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n723 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n724 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set42 set604) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
