import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets06
import BinaryRank56Sets13
import BinaryRank56Sets18
import BinaryRank56Sets19
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Tree012

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n183 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set249 set760) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n184 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n185 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n186 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set195 set758) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n182 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set195 set760) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n183 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n178 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set195 set764) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n179 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n182 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n187 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set162 set762) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n177 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set162 set764) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n178 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n187 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n188 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set116 set967) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n176 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set116 set989) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n177 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n188 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n140 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set116 set991) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n141 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n176 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n191 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set163 set527) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n192 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set136 set921) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n190 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set136 set925) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n191 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n192 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
