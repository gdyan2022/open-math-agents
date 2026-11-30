import BinaryFixed8039Clash0
import BinaryFixed8039Clash1
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree00
import BinaryFixed8039Tree24
import BinaryFixed8039Tree26

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node308 {X : Finset ℕ} (c : Context X) (h : Bounds X set16 set424) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact node309 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node334 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node335 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set423) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node307 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set424) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact node308 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node335 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node336 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set418) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node306 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set425) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact node307 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node336 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node18 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set430) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 3086977∈X
  · exact node19 c (admitChoice h (req 3086977 hp) (kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node306 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node16 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set431) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1048573∈X
  · exact node17 c (admitChoice h (req 1048573 hp) (kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node18 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node14 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set434) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact node15 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node16 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node337 {X : Finset ℕ} (c : Context X) (h : Bounds X set7 set375) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node13 {X : Finset ℕ} (c : Context X) (h : Bounds X set7 set434) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact node14 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node337 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node338 {X : Finset ℕ} (c : Context X) (h : Bounds X set5 set433) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node12 {X : Finset ℕ} (c : Context X) (h : Bounds X set5 set434) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact node13 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node338 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
