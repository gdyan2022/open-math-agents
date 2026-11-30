import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryRankFreeBoxData
import BinaryRankFreeTree15
import BinaryRankFreeTree16

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case219 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set301) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact case220 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case225 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case211 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set302) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case212 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case219 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case209 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set305) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case210 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case211 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case207 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set76 set307) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact case208 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case209 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case233 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set101 set221) : covered X := by
  refine ⟨(14:Fin 25),?_⟩
  have lo:(boxes (14:Fin 25)).1=set101:=by decide +kernel
  have hi:(boxes (14:Fin 25)).2=set221:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case235 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set105 set297) : covered X := by
  refine ⟨(15:Fin 25),?_⟩
  have lo:(boxes (15:Fin 25)).1=set105:=by decide +kernel
  have hi:(boxes (15:Fin 25)).2=set297:=by decide +kernel
  rw [lo,hi]
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case236 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set92 set296) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case234 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set92 set297) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact case235 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case236 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case232 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set92 set299) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact case233 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case234 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case237 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set82 set303) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case231 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set82 set306) : covered X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact case232 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact case237 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem case238 {X : Finset ℕ} (c : Abundance X) (h : Bounds X set65 set304) : covered X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatRankFreeBoxes
