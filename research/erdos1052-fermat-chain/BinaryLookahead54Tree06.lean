import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Tree05
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n96 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set136 FermatFixed8039Box.set257) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n97 c (admitChoice h (req 59860992511 hp) (FermatFixed8039Box.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n98 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n94 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set136 FermatFixed8039Box.set269) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n95 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n96 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n105 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set159 FermatFixed8039Box.set210) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n107 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set163 FermatFixed8039Box.set174) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n109 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set166 FermatFixed8039Box.set196) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n111 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set169 FermatFixed8039Box.set175) : False := by
  exact c.close FermatFixed8039Box.set169 FermatFixed8039Box.set175 h 532373602687 32 12102252460489032860391307863828744884093883174783084277373229847917723475144343552 6051126230273044367359875158028412199779098603533188523298909045976260191671260637 [6787593447576,10930488663556] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n112 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set142 FermatFixed8039Box.set215) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n110 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set142 FermatFixed8039Box.set216) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n111 c (admitChoice h (req 404616347647 hp) (FermatFixed8039Box.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n112 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n108 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set142 FermatFixed8039Box.set217) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact n109 c (admitChoice h (req 119723583487 hp) (FermatFixed8039Box.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n110 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n106 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set142 FermatFixed8039Box.set218) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n107 c (admitChoice h (req 88114671487 hp) (FermatFixed8039Box.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n108 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n104 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set142 FermatFixed8039Box.set219) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n105 c (admitChoice h (req 59860992511 hp) (FermatFixed8039Box.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n106 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n114 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set157 FermatFixed8039Box.set209) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
