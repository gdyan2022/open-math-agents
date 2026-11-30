import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree01
import BinaryRankFreeTree02
import BinaryRankFreeTree03

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case76 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set323) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case74 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set324) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case75 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case76 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case58 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set331) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case59 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case74 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case48 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set332) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case49 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case58 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case46 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set333) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case47 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case48 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case44 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set78 set334) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case45 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case46 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case80 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set100 set195) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case82 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set111 set277) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case85 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set139 set267) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case87 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set148 set213) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case89 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set161 set173) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case91 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set165 set190) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatRankFreeBoxes
