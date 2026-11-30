import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree04
import BinaryRankFreeTree07

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case123 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set97 set203) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case117 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set97 set205) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case118 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case123 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case124 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set79 set325) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case116 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set79 set327) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case117 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case124 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case78 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set79 set329) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case79 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case116 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case127 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set98 set194) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case128 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set87 set276) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case126 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set87 set278) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case127 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case128 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case129 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set326) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case125 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set328) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case126 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case129 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case77 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set329) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case78 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case125 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case43 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set335) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact case44 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case77 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
