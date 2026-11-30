import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree20

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case264 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set30 set183) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case265 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case266 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case269 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set41 set172) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case270 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set34 set171) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case268 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set34 set172) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case269 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case270 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case271 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set23 set184) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case267 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set23 set185) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact case268 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case271 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case263 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set23 set186) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case264 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case267 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case273 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set26 set266) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case274 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set15 set343) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case272 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set15 set344) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case273 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case274 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case262 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set15 set345) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact case263 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case272 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case24 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set15 set372) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact case25 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case262 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
