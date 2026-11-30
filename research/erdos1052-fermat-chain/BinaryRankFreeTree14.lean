import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree09
import BinaryRankFreeTree11
import BinaryRankFreeTree13

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case193 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set107 set348) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact case194 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case195 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case187 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set107 set354) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case188 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case193 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case196 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set352) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case186 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set354) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case187 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case196 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case164 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set355) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case165 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case186 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case140 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set357) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case141 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case164 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case138 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set360) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case139 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case140 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case136 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set362) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact case137 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case138 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case134 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set364) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact case135 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case136 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case132 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set57 set366) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact case133 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case134 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case199 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set69 set281) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case201 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set75 set284) : covered X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatRankFreeBoxes
