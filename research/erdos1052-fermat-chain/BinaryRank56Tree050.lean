import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Tree049

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n620 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set89 set492) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n621 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n622 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n616 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set89 set494) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n617 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n620 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n604 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set89 set496) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n605 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n616 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n624 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set97 set488) : False := by
  exact c.close set97 set488 h 4295032831 33 55710828858342466637082859243645557555085746451693349166383104 27855414443375896157468264686180921381298372396981731880381569 [64713164054,115475306880,699957053151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n625 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set68 set493) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n623 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set68 set495) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n624 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n625 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n603 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set68 set496) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n604 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n623 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n628 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set101 set633) : False := by
  exact c.close set101 set633 h 4295032831 33 456376146260192545764686324697554369125034330770730614939508015104 228188073249926589450729475337963049309528753996174012739141426993 [62840578518,109472334809,521146753086] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n629 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set80 set639) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n627 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set80 set642) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n628 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n629 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n630 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set50 set640) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n626 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set50 set642) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n627 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n630 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
