import BinaryFixed1021Clash2
import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Clash5
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree11

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node166 {X : Finset ℕ} (c : Context X) (h : Bounds X set172 set277) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact node167 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node170 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node171 {X : Finset ℕ} (c : Context X) (h : Bounds X set87 set182) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node165 {X : Finset ℕ} (c : Context X) (h : Bounds X set87 set277) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2524471241377∈X
  · exact node166 c (admitChoice h (req 2524471241377 hp) (kill2524471241377 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node171 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node163 {X : Finset ℕ} (c : Context X) (h : Bounds X set87 set278) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node164 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node165 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node161 {X : Finset ℕ} (c : Context X) (h : Bounds X set87 set279) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node162 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node163 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node172 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set397) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node160 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set398) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node161 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node172 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node158 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set399) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node159 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node160 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node156 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set400) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node157 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node158 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node154 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set401) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node155 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node156 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node152 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set402) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1605896191∈X
  · exact node153 c (admitChoice h (req 1605896191 hp) (kill1605896191 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node154 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node150 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set403) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node151 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node152 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
