import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree25

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case325 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set46 set380) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact case326 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case329 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case323 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set46 set382) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact case324 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case325 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case330 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set40 set383) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case322 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set40 set384) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact case323 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case330 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case331 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set32 set381) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case321 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set32 set384) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact case322 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case331 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case332 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set20 set419) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case320 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set20 set420) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact case321 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case332 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case310 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set20 set421) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case311 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case320 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case333 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set19 set408) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case309 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set19 set422) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 33554167∈X
  · exact case310 c (admitChoice h (req 33554167 hp) (kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case333 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case334 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set16 set189) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
