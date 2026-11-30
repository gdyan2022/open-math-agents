import BinaryFixed1021Clash1
import BinaryFixed1021Clash2
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree10
import BinaryFixed1021Tree13
import BinaryFixed1021Tree23
import BinaryFixed1021Tree27

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node351 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set412) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node352 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node353 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node301 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set413) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node302 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node351 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node173 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set414) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact node174 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node301 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node145 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set415) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 401473663∈X
  · exact node146 c (admitChoice h (req 401473663 hp) (kill401473663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node173 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node143 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set416) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node144 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node145 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node141 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set417) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node142 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node143 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node354 {X : Finset ℕ} (c : Context X) (h : Bounds X set23 set395) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node140 {X : Finset ℕ} (c : Context X) (h : Bounds X set23 set418) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33554167∈X
  · exact node141 c (admitChoice h (req 33554167 hp) (kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node354 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node355 {X : Finset ℕ} (c : Context X) (h : Bounds X set19 set335) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node139 {X : Finset ℕ} (c : Context X) (h : Bounds X set19 set419) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 8123383∈X
  · exact node140 c (admitChoice h (req 8123383 hp) (kill8123383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node355 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node137 {X : Finset ℕ} (c : Context X) (h : Bounds X set19 set420) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 6273031∈X
  · exact node138 c (admitChoice h (req 6273031 hp) (kill6273031 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node139 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node356 {X : Finset ℕ} (c : Context X) (h : Bounds X set17 set396) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed1021Box
