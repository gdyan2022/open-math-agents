import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree04

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case92 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set126 set206) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case90 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set126 set207) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact case91 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case92 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case88 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set126 set208) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact case89 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case90 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case86 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set126 set213) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact case87 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case88 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case84 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set126 set270) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact case85 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case86 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case95 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set149 set269) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case97 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set158 set253) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case99 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set162 set181) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case101 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set168 set180) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case102 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set136 set254) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case100 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set136 set255) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact case101 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case102 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case98 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set136 set256) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact case99 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case100 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
