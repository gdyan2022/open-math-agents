import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case23 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set18 set427) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case26 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set24 set187) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case28 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set28 set287) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case30 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set33 set245) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case34 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set49 set350) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case36 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set55 set339) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case38 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set60 set263) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case40 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set64 set273) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case42 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set71 set336) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case45 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set86 set334) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case47 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set90 set280) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case50 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set114 set204) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatRankFreeBoxes
