import BinaryRank56Clash02
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Tree051
import BinaryRank56Tree058

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set42 set605) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n637 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n724 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n725 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set35 set602) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n635 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set35 set605) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n636 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n725 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n726 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set25 set765) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set25 set766) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n635 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n726 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n566 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set25 set767) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n567 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n634 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n728 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set29 set661) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n729 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set22 set877) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n727 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set22 set878) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n728 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n729 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n565 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set22 set879) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n566 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n727 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n730 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set17 set880) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n564 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set17 set881) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact n565 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n730 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
