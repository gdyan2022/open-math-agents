import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25
import BinaryRank56Tree014
import BinaryRank56Tree015
import BinaryRank56Tree016
import BinaryRank56Tree025
import BinaryRank56Tree026

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n352 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set221 set956) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n353 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set182 set968) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n351 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set182 set969) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n352 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n353 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n337 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set182 set972) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n338 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n351 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n354 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set971) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set972) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n337 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n354 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n228 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1009) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n229 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n336 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n204 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1010) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n205 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n202 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1011) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n203 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n200 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1012) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n201 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n202 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n198 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1013) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n199 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n196 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set57 set1014) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n197 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n198 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
