import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets11
import BinaryRank56Sets14
import BinaryRank56Sets16
import BinaryRank56Tree061

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n739 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set44 set659) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact n740 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n759 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set37 set658) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n738 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set37 set660) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n739 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n760 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n761 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set27 set657) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n737 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set27 set660) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n738 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n761 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n770 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set108 set570) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set111 set479) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n774 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set127 set566) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n776 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set144 set562) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n777 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set92 set564) : False := by
  exact c.close set92 set564 h 16636960663 32 15313909698848894163592672585977110852482491493456027946601936791684513792 7656954850330403156338747514671696563442101702031410332147832986867941039 [270457433970,532546021761] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n775 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set92 set565) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n776 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n777 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n773 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set92 set566) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n774 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n775 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
