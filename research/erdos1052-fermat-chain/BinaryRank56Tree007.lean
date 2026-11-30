import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Tree006

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n61 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set239 set812) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n62 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n113 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n114 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set222 set935) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n60 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set222 set937) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n61 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n114 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n119 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set291 set535) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n121 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set301 set443) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n122 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set276 set865) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n120 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set276 set866) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n121 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n122 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n118 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set276 set868) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n119 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n120 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n124 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set286 set663) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n125 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set260 set856) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n123 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set260 set860) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n124 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n125 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n117 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set260 set873) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n118 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n123 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
