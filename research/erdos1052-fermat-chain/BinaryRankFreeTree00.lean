import BinaryFixed8039Clash0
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
theorem case2 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set3 set440) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case4 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set4 set426) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case7 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set8 set436) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case8 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set6 set435) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case6 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set6 set436) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact case7 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case8 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case9 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set1 set374) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case5 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set1 set436) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact case6 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case9 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case3 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set1 set437) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact case4 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case5 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case1 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set1 set440) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact case2 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case3 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case15 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set10 set432) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case17 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set11 set373) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case20 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set14 set429) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatRankFreeBoxes
