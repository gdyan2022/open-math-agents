import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree02

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case67 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set154 set320) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case68 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set137 set258) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case66 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set137 set321) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact case67 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case68 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case64 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set137 set322) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case65 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case66 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case71 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set155 set317) : covered X := by
  refine ⟨(2:Fin 25),?_⟩
  have lo:(boxes (2:Fin 25)).1=set155:=by decide +kernel
  have hi:(boxes (2:Fin 25)).2=set317:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case72 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set144 set220) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case70 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set144 set318) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact case71 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case72 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case73 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set109 set316) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case69 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set109 set318) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case70 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case73 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case63 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set109 set330) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact case64 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case69 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case59 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set109 set331) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case60 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case63 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case75 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set124 set271) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
