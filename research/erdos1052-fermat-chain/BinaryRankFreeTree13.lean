import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree12

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case184 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set127 set226) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case185 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set94 set238) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case183 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set94 set241) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case184 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case185 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case175 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set94 set243) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case176 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case183 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case165 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set94 set244) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case166 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case175 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case189 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set134 set291) : covered X := by
  refine ⟨(8:Fin 25),?_⟩
  have lo:(boxes (8:Fin 25)).1=set134:=by decide +kernel
  have hi:(boxes (8:Fin 25)).2=set291:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case191 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set138 set346) : covered X := by
  refine ⟨(9:Fin 25),?_⟩
  have lo:(boxes (9:Fin 25)).1=set138:=by decide +kernel
  have hi:(boxes (9:Fin 25)).2=set346:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case192 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set121 set319) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case190 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set121 set353) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact case191 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case192 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case188 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set121 set354) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case189 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case190 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case194 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set129 set290) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case195 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set107 set347) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
