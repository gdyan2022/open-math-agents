import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node148 {X : Finset ℕ} (c : Context X) (h : Bounds X set125 set289) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node150 {X : Finset ℕ} (c : Context X) (h : Bounds X set135 set288) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node152 {X : Finset ℕ} (c : Context X) (h : Bounds X set141 set252) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node154 {X : Finset ℕ} (c : Context X) (h : Bounds X set156 set246) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node156 {X : Finset ℕ} (c : Context X) (h : Bounds X set160 set177) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node158 {X : Finset ℕ} (c : Context X) (h : Bounds X set164 set231) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node161 {X : Finset ℕ} (c : Context X) (h : Bounds X set170 set176) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node162 {X : Finset ℕ} (c : Context X) (h : Bounds X set167 set178) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node160 {X : Finset ℕ} (c : Context X) (h : Bounds X set167 set179) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 532373602687∈X
  · exact node161 c (admitChoice h (req 532373602687 hp) (kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node162 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node163 {X : Finset ℕ} (c : Context X) (h : Bounds X set88 set247) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node159 {X : Finset ℕ} (c : Context X) (h : Bounds X set88 set248) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact node160 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node163 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node157 {X : Finset ℕ} (c : Context X) (h : Bounds X set88 set249) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node158 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node159 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
