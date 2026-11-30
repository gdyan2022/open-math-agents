import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree01
import BinaryRankFreeTree21

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case22 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set15 set428) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact case23 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case24 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case283 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set58 set398) : covered X := by
  refine ⟨(18:Fin 25),?_⟩
  have lo:(boxes (18:Fin 25)).1=set58:=by decide +kernel
  have hi:(boxes (18:Fin 25)).2=set398:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case285 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set66 set393) : covered X := by
  refine ⟨(19:Fin 25),?_⟩
  have lo:(boxes (19:Fin 25)).1=set66:=by decide +kernel
  have hi:(boxes (19:Fin 25)).2=set393:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case287 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set73 set396) : covered X := by
  refine ⟨(20:Fin 25),?_⟩
  have lo:(boxes (20:Fin 25)).1=set73:=by decide +kernel
  have hi:(boxes (20:Fin 25)).2=set396:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case288 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set50 set395) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case286 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set50 set396) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case287 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case288 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case284 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set50 set397) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case285 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case286 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case282 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set50 set398) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case283 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case284 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case289 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set45 set390) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case281 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set45 set400) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact case282 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case289 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case290 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set39 set401) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case280 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set39 set402) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact case281 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case290 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
