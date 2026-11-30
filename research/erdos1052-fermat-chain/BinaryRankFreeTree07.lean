import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree04
import BinaryRankFreeTree05
import BinaryRankFreeTree06

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case115 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set211) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case113 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set212) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact case114 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case115 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case103 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set219) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case104 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case113 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case93 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set274) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact case94 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case103 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case83 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set275) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case84 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case93 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case81 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set277) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case82 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case83 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case79 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set91 set279) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case80 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case81 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case119 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set132 set192) : covered X := by
  refine ⟨(4:Fin 25),?_⟩
  have lo:(boxes (4:Fin 25)).1=set132:=by decide +kernel
  have hi:(boxes (4:Fin 25)).2=set192:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case121 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set146 set201) : covered X := by
  refine ⟨(5:Fin 25),?_⟩
  have lo:(boxes (5:Fin 25)).1=set146:=by decide +kernel
  have hi:(boxes (5:Fin 25)).2=set201:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case122 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set115 set199) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case120 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set115 set201) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case121 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case122 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case118 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set115 set205) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case119 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case120 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
