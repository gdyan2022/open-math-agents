import BinaryFixed1021Clash4
import BinaryFixed1021Clash5
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree14

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node203 {X : Finset ℕ} (c : Context X) (h : Bounds X set175 set218) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7662161135647∈X
  · exact node204 c (admitChoice h (req 7662161135647 hp) (kill7662161135647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node207 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node213 {X : Finset ℕ} (c : Context X) (h : Bounds X set177 set203) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node214 {X : Finset ℕ} (c : Context X) (h : Bounds X set173 set213) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node212 {X : Finset ℕ} (c : Context X) (h : Bounds X set173 set215) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7662161135647∈X
  · exact node213 c (admitChoice h (req 7662161135647 hp) (kill7662161135647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node214 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node202 {X : Finset ℕ} (c : Context X) (h : Bounds X set173 set218) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4918866309127∈X
  · exact node203 c (admitChoice h (req 4918866309127 hp) (kill4918866309127 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node212 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node215 {X : Finset ℕ} (c : Context X) (h : Bounds X set170 set216) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node201 {X : Finset ℕ} (c : Context X) (h : Bounds X set170 set218) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact node202 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node215 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node216 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set363) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node200 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set365) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 325865498407∈X
  · exact node201 c (admitChoice h (req 325865498407 hp) (kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node216 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node198 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set367) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node199 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node200 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node196 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set371) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node197 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node198 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node194 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set382) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node195 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node196 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
