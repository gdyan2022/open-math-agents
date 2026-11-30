import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree01
import BinaryRankFreeTree08

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case41 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set336) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case42 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case43 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case39 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set337) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case40 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case41 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case37 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set338) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact case38 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case39 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case35 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set339) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case36 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case37 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case33 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set43 set351) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact case34 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case35 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case133 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set63 set286) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case135 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set68 set308) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case137 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set74 set362) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case139 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set80 set360) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case142 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set99 set232) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case144 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set110 set312) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case146 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set117 set311) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatRankFreeBoxes
