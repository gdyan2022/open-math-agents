import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree22

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case291 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set31 set399) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case279 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set31 set402) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case280 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case291 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case296 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set51 set385) : covered X := by
  refine ⟨(21:Fin 25),?_⟩
  have lo:(boxes (21:Fin 25)).1=set51:=by decide +kernel
  have hi:(boxes (21:Fin 25)).2=set385:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case297 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set47 set376) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case295 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set47 set387) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact case296 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case297 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case298 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set42 set388) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case294 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set42 set389) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact case295 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case298 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case299 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set35 set386) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case293 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set35 set389) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case294 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case299 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case300 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set25 set411) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case292 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set25 set412) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact case293 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case300 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case278 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set25 set414) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case279 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case292 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
