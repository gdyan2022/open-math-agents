import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Sets00
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatMiddle16Tree00
import FermatMiddle16Tree16
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v16 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1027) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1048573∈X
  · exact v17 c few miss (admitChoice h (req 1048573 hp) (FermatRank56Midwindow.kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v18 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v14 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1015423∈X
  · exact v15 c few miss (admitChoice h (req 1015423 hp) (FermatRank56Midwindow.kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v16 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v551 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v13 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp:524287∈X
  · exact v14 c few miss (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v551 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v552 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v12 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False := by
  have req:=forces c.law c.sub
  by_cases hp:262147∈X
  · exact v13 c few miss (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v552 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v553 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v11 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False := by
  have req:=forces c.law c.sub
  by_cases hp:155383∈X
  · exact v12 c few miss (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v553 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v554 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v10 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False := by
  have req:=forces c.law c.sub
  by_cases hp:131071∈X
  · exact v11 c few miss (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v554 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v0 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1037) : False := by
  have req:=forces c.law c.sub
  by_cases hp:63463∈X
  · exact v1 c few miss (admitChoice h (req 63463 hp) (FermatRank56Midwindow.kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v10 c few miss (exclude h req hp (by decide +kernel))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v0
