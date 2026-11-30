import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree01

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case52 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set128 set191) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case54 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set143 set200) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case56 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set151 set193) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case57 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set96 set197) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case55 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set96 set198) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact case56 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case57 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case53 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set96 set200) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case54 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case55 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case51 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set96 set202) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case52 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case53 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case49 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set96 set204) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case50 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case51 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case61 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set140 set268) : covered X := by
  refine ⟨(0:Fin 25),?_⟩
  have lo:(boxes (0:Fin 25)).1=set140:=by decide +kernel
  have hi:(boxes (0:Fin 25)).2=set268:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case62 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set130 set214) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case60 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set130 set272) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact case61 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case62 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case65 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set150 set322) : covered X := by
  refine ⟨(1:Fin 25),?_⟩
  have lo:(boxes (1:Fin 25)).1=set150:=by decide +kernel
  have hi:(boxes (1:Fin 25)).2=set322:=by decide +kernel
  rw [lo,hi]
  exact h
end FermatRankFreeBoxes
