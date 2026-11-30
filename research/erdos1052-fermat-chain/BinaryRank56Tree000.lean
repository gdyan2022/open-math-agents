import BinaryRank56Clash00
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets22
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set3 set1036) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set4 set1032) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set8 set1034) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set6 set1033) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set6 set1034) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact n7 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set1 set884) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set1 set1034) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact n6 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set1 set1035) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact n4 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set1 set1036) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact n2 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n15 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set10 set981) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n17 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set11 set984) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n20 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set14 set1021) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
