import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree24

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case314 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set52 set392) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case315 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case316 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case317 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set44 set403) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case313 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set44 set405) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact case314 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case317 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case318 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set37 set406) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case312 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set37 set407) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact case313 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case318 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case319 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set27 set404) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case311 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set27 set407) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case312 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case319 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case324 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set53 set382) : covered X := by
  refine ⟨(23:Fin 25),?_⟩
  have lo:(boxes (23:Fin 25)).1=set53:=by decide +kernel
  have hi:(boxes (23:Fin 25)).2=set382:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case327 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set67 set377) : covered X := by
  refine ⟨(24:Fin 25),?_⟩
  have lo:(boxes (24:Fin 25)).1=set67:=by decide +kernel
  have hi:(boxes (24:Fin 25)).2=set377:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case328 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set56 set378) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case326 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set56 set380) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case327 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case328 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case329 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set46 set379) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
