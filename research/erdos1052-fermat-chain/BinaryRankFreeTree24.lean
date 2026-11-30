import BinaryFixed8039Clash1
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree00
import BinaryRankFreeTree22
import BinaryRankFreeTree23

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case302 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set29 set394) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case303 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set22 set410) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case301 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set22 set413) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact case302 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case303 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case277 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set22 set415) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact case278 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case301 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case304 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set17 set409) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case276 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set17 set416) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact case277 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case304 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case305 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set12 set188) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case275 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set12 set417) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact case276 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case305 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case21 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set12 set428) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact case22 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case275 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case19 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set12 set430) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact case20 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case21 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case315 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set59 set392) : covered X := by
  refine ⟨(22:Fin 25),?_⟩
  have lo:(boxes (22:Fin 25)).1=set59:=by decide +kernel
  have hi:(boxes (22:Fin 25)).2=set392:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case316 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set52 set391) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
