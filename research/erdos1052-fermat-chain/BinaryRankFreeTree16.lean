import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree15

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case214 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set95 set224) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case215 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case216 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case212 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set95 set225) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact case213 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case214 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case221 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set116 set301) : covered X := by
  refine ⟨(11:Fin 25),?_⟩
  have lo:(boxes (11:Fin 25)).1=set116:=by decide +kernel
  have hi:(boxes (11:Fin 25)).2=set301:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case223 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set120 set295) : covered X := by
  refine ⟨(12:Fin 25),?_⟩
  have lo:(boxes (12:Fin 25)).1=set120:=by decide +kernel
  have hi:(boxes (12:Fin 25)).2=set295:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case224 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set103 set292) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case222 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set103 set295) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case223 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case224 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case220 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set103 set301) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case221 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case222 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case227 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set122 set300) : covered X := by
  refine ⟨(13:Fin 25),?_⟩
  have lo:(boxes (13:Fin 25)).1=set122:=by decide +kernel
  have hi:(boxes (13:Fin 25)).2=set300:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case228 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set108 set293) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case226 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set108 set300) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact case227 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case228 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case229 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set294) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case225 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set300) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact case226 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case229 c (exclude h req hp (by decide +kernel))
end FermatRankFreeBoxes
