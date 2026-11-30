import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import BinaryRank56Tree000
import BinaryRank56Tree065

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n16 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set9 set1027) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1048573∈X
  · exact n17 c (admitChoice h (req 1048573 hp) (kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n18 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n14 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set9 set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact n15 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n16 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n799 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set7 set982) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n13 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set7 set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact n14 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n799 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n800 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set5 set871) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n12 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set5 set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact n13 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n800 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n801 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set2 set1029) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n11 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set2 set1031) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact n12 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n801 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n802 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set0 set1030) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set0 set1031) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact n11 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n802 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set0 set1037) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 63463∈X
  · exact n1 c (admitChoice h (req 63463 hp) (kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
