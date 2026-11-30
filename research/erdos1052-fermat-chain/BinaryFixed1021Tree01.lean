import BinaryFixed1021Clash0
import BinaryFixed1021Clash1
import BinaryFixed1021Clash2
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree00

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node19 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set440) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node20 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node21 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node17 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set441) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node18 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node19 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node15 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set442) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 50184223∈X
  · exact node16 c (admitChoice h (req 50184223 hp) (kill50184223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node17 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node13 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set443) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 8662657∈X
  · exact node14 c (admitChoice h (req 8662657 hp) (kill8662657 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node15 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node11 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set444) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 6273031∈X
  · exact node12 c (admitChoice h (req 6273031 hp) (kill6273031 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node13 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node9 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set446) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 3136513∈X
  · exact node10 c (admitChoice h (req 3136513 hp) (kill3136513 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node11 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node24 {X : Finset ℕ} (c : Context X) (h : Bounds X set6 set436) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node8 {X : Finset ℕ} (c : Context X) (h : Bounds X set6 set446) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1568257∈X
  · exact node9 c (admitChoice h (req 1568257 hp) (kill1568257 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node24 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node6 {X : Finset ℕ} (c : Context X) (h : Bounds X set6 set447) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact node7 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node8 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node25 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set274) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node5 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set447) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact node6 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node25 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node3 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set448) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact node4 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node5 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
