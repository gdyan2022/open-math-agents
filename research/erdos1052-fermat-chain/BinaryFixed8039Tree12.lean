import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree11

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node174 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set234) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node172 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set236) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact node173 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node174 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node170 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set239) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node171 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node172 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node168 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set242) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node169 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node170 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node166 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set244) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact node167 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node168 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node177 {X : Finset ℕ} (c : Context X) (h : Bounds X set133 set228) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node179 {X : Finset ℕ} (c : Context X) (h : Bounds X set147 set240) : goalBox X := by
  exact c.fail set147 h.lower 184665717475723768011341977902660291810514574810532902181598355833705497362432 92332858737866967895091935493785890347061214998559155840419048635378098241021 30 262 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node181 {X : Finset ℕ} (c : Context X) (h : Bounds X set153 set230) : goalBox X := by
  exact c.fail set153 h.lower 171978103047468310974408770662230475970283487409955431622942981619712 85989051524061445921068245841661286127256441295216288634281750583583 30 232 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node182 {X : Finset ℕ} (c : Context X) (h : Bounds X set118 set235) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node180 {X : Finset ℕ} (c : Context X) (h : Bounds X set118 set237) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact node181 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node182 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node178 {X : Finset ℕ} (c : Context X) (h : Bounds X set118 set240) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node179 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node180 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node176 {X : Finset ℕ} (c : Context X) (h : Bounds X set118 set243) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node177 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node178 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
