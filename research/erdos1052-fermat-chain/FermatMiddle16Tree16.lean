import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25
import FermatMiddle16Tree15
import FermatMiddleCardQuota

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v529 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set60 FermatRank56Midwindow.set656) : False := by
  exact exhausted (t:=2079620083) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v530 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set52 FermatRank56Midwindow.set655) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v528 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set52 FermatRank56Midwindow.set656) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact v529 c few miss (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v530 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v531 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set44 FermatRank56Midwindow.set627) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v527 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set44 FermatRank56Midwindow.set659) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact v528 c few miss (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v531 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v532 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set37 FermatRank56Midwindow.set658) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v526 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set37 FermatRank56Midwindow.set660) : False := by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact v527 c few miss (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v532 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v533 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set27 FermatRank56Midwindow.set657) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v525 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set27 FermatRank56Midwindow.set660) : False := by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact v526 c few miss (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v533 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v539 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set61 FermatRank56Midwindow.set611) : False := by
  exact exhausted (t:=2079620083) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v540 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set610) : False := by
  exact exhausted (t:=2079620083) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v538 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set611) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact v539 c few miss (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v540 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v542 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set56 FermatRank56Midwindow.set575) : False := by
  exact exhausted (t:=2079620083) c few h (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v543 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set574) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v541 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set575) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact v542 c few miss (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v543 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v537 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set613) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact v538 c few miss (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v541 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v544 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set614) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v536 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set615) : False := by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact v537 c few miss (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v544 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v545 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set612) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v535 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set615) : False := by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact v536 c few miss (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v545 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v546 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set769) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v534 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set770) : False := by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact v535 c few miss (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v546 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v524 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set771) : False := by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact v525 c few miss (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v534 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v547 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set772) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v523 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set773) : False := by
  have req:=forces c.law c.sub
  by_cases hp:33554167∈X
  · exact v524 c few miss (admitChoice h (req 33554167 hp) (FermatRank56Midwindow.kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v547 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v548 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set777) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v522 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set778) : False := by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact v523 c few miss (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v548 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v549 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set768) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v521 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set778) : False := by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact v522 c few miss (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v549 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v550 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set780) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v520 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set781) : False := by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact v521 c few miss (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v550 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v18 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1026) : False := by
  have req:=forces c.law c.sub
  by_cases hp:3086977∈X
  · exact v19 c few miss (admitChoice h (req 3086977 hp) (FermatRank56Midwindow.kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v520 c few miss (exclude h req hp (by decide +kernel))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v18
