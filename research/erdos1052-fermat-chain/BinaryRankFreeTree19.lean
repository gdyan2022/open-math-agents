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
import BinaryRankFreeTree15
import BinaryRankFreeTree18

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case197 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set48 set365) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact case198 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case205 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case131 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set48 set366) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case132 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case197 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case253 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set85 set262) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case255 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set104 set260) : covered X := by
  refine ⟨(17:Fin 25),?_⟩
  have lo:(boxes (17:Fin 25)).1=set104:=by decide +kernel
  have hi:(boxes (17:Fin 25)).2=set260:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case256 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set77 set259) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case254 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set77 set260) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact case255 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case256 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case252 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set77 set262) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case253 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case254 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case257 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set70 set261) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case251 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set70 set262) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case252 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case257 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case258 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set62 set264) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case250 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set62 set265) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case251 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case258 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case259 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set54 set340) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
