import BinaryFixed1021Clash1
import BinaryFixed1021Clash2
import BinaryFixed1021Clash3
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree02
import BinaryFixed1021Tree03
import BinaryFixed1021Tree05
import BinaryFixed1021Tree07
import BinaryFixed1021Tree08

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node85 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set349) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node86 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node109 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node57 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set350) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node58 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node85 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node55 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set351) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node56 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node57 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node53 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set352) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node54 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node55 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node51 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set353) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1605896191∈X
  · exact node52 c (admitChoice h (req 1605896191 hp) (kill1605896191 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node53 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node49 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set354) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node50 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node51 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node47 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set355) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node48 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node49 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node45 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set356) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact node46 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node47 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node43 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set357) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node44 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node45 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node41 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set358) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node42 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node43 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node130 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set340) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node40 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set359) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33554167∈X
  · exact node41 c (admitChoice h (req 33554167 hp) (kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node130 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
