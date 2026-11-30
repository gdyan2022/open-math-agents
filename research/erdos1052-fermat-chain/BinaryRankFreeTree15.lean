import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree14

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case203 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set81 set283) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case204 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set61 set282) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case202 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set61 set283) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case203 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case204 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case200 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set61 set284) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case201 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case202 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case198 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set61 set285) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case199 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case200 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case208 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set84 set307) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case210 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set89 set298) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case213 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set106 set225) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case215 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set113 set224) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case217 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set119 set223) : covered X := by
  refine ⟨(10:Fin 25),?_⟩
  have lo:(boxes (10:Fin 25)).1=set119:=by decide +kernel
  have hi:(boxes (10:Fin 25)).2=set223:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case218 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set95 set222) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case216 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set95 set223) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case217 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case218 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
