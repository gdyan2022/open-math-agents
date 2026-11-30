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
import BinaryRankFreeTree09
import BinaryRankFreeTree19

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case249 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set54 set342) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact case250 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case259 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case260 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set36 set341) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case248 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set36 set342) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case249 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case260 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case130 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set36 set367) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact case131 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case248 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case32 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set36 set368) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact case33 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case130 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case261 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set21 set349) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case31 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set21 set368) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case32 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case261 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case29 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set21 set369) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact case30 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case31 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case27 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set21 set370) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case28 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case29 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case25 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set21 set371) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact case26 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case27 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case265 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set38 set183) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case266 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set30 set182) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
