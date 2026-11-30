import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets22
import BinaryRank56Tree038

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n492 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set313 set452) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact n493 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n494 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n499 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set250 set457) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n491 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set250 set459) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n492 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n499 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n500 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set196 set455) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n490 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set196 set459) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n491 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n488 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set196 set462) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n489 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n490 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n501 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set166 set460) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n487 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set166 set462) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n488 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n501 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n477 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set166 set463) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n478 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n487 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n505 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set215 set902) : False := by
  exact c.close set215 set902 h 34360131583 32 198283304312652314384651188040970156180994181935646052800482997828283981416764924755968 99141652162840476101317949169479882208553824562183051308070955626516692738284066827813 [487009143017,846909198977,3999898398442] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n506 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set201 set899) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n504 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set201 set902) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n505 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n506 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
