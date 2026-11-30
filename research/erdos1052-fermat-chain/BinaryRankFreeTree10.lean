import BinaryFixed8039Clash4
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
theorem case148 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set125 set289) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case150 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set135 set288) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case152 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set141 set252) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case154 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set156 set246) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case156 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set160 set177) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case158 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set164 set231) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case161 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set170 set176) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case162 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set167 set178) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case160 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set167 set179) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 532373602687∈X
  · exact case161 c (admitChoice h (req 532373602687 hp) (kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case162 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case163 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set88 set247) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case159 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set88 set248) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact case160 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case163 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case157 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set88 set249) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact case158 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case159 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
