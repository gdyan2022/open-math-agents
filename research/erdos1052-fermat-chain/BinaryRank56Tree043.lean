import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets25
import BinaryRank56Tree042

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n542 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set200 set472) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n540 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set200 set475) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n541 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n542 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n543 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set176 set473) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n539 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set176 set475) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n540 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n543 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n544 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set93 set474) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n538 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set93 set475) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n539 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n544 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n536 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set93 set477) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n537 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n538 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n545 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set77 set476) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n535 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set77 set477) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n536 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n545 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n546 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set64 set669) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n534 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set64 set670) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n535 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n546 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n547 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set54 set1007) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
