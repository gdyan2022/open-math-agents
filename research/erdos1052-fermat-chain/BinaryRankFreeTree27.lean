import BinaryFixed8039Clash0
import BinaryFixed8039Clash1
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree00
import BinaryRankFreeTree24
import BinaryRankFreeTree26

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case308 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set16 set424) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact case309 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case334 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case335 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set13 set423) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case307 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set13 set424) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact case308 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case335 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case336 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set9 set418) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case306 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set9 set425) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact case307 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case336 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case18 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set9 set430) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 3086977∈X
  · exact case19 c (admitChoice h (req 3086977 hp) (kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case306 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case16 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set9 set431) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1048573∈X
  · exact case17 c (admitChoice h (req 1048573 hp) (kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case18 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case14 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set9 set434) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact case15 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case16 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case337 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set7 set375) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case13 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set7 set434) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact case14 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case337 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case338 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set5 set433) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case12 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set5 set434) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact case13 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case338 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
