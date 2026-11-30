import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree11

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case174 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set112 set234) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case172 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set112 set236) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact case173 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case174 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case170 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set112 set239) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case171 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case172 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case168 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set112 set242) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case169 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case170 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case166 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set112 set244) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case167 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case168 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case177 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set133 set228) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case179 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set147 set240) : covered X := by
  refine ⟨(6:Fin 25),?_⟩
  have lo:(boxes (6:Fin 25)).1=set147:=by decide +kernel
  have hi:(boxes (6:Fin 25)).2=set240:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case181 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set153 set230) : covered X := by
  refine ⟨(7:Fin 25),?_⟩
  have lo:(boxes (7:Fin 25)).1=set153:=by decide +kernel
  have hi:(boxes (7:Fin 25)).2=set230:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case182 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set118 set235) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case180 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set118 set237) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact case181 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case182 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case178 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set118 set240) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case179 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case180 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case176 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set118 set243) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case177 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case178 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
