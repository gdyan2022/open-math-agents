import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree17

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case230 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set65 set306) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case231 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case238 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case206 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set65 set307) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case207 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case230 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case243 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set102 set233) : covered X := by
  refine ⟨(16:Fin 25),?_⟩
  have lo:(boxes (16:Fin 25)).1=set102:=by decide +kernel
  have hi:(boxes (16:Fin 25)).2=set233:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case244 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set93 set313) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case242 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set93 set315) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case243 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case244 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case245 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set83 set356) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case241 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set83 set361) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case242 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case245 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case246 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set72 set358) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case240 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set72 set361) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case241 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case246 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case247 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set48 set359) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case239 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set48 set361) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case240 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case247 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case205 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set48 set363) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case206 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case239 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
