import BinaryFixed8039Clash0
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree00
import BinaryRankFreeTree27

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case339 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set2 set439) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case11 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set2 set441) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact case12 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case339 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case340 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set0 set438) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case10 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set0 set441) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact case11 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case340 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case0 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set0 set442) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 63463∈X
  · exact case1 c (admitChoice h (req 63463 hp) (kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case10 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
