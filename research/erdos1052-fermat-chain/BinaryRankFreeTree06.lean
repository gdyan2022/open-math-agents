import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree05

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case96 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set136 set257) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact case97 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case98 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case94 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set136 set269) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case95 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case96 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case105 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set159 set210) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case107 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set163 set174) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case109 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set166 set196) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case111 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set169 set175) : covered X := by
  refine ⟨(3:Fin 25),?_⟩
  have lo:(boxes (3:Fin 25)).1=set169:=by decide +kernel
  have hi:(boxes (3:Fin 25)).2=set175:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case112 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set142 set215) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case110 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set142 set216) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact case111 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case112 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case108 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set142 set217) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact case109 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case110 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case106 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set142 set218) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact case107 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case108 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case104 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set142 set219) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact case105 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case106 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case114 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set157 set209) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
