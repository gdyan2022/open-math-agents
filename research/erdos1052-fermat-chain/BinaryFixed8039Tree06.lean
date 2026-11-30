import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree05

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node96 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set257) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact node97 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node98 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node94 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set269) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node95 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node96 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node105 {X : Finset ℕ} (c : Context X) (h : Bounds X set159 set210) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node107 {X : Finset ℕ} (c : Context X) (h : Bounds X set163 set174) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node109 {X : Finset ℕ} (c : Context X) (h : Bounds X set166 set196) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node111 {X : Finset ℕ} (c : Context X) (h : Bounds X set169 set175) : goalBox X := by
  exact c.fail set169 h.lower 12102252460489032860391307863828744884093883174783084277373229847917723475144343552 6051126230273044367359875158028412199779098603533188523298909045976260191671260637 30 278 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node112 {X : Finset ℕ} (c : Context X) (h : Bounds X set142 set215) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node110 {X : Finset ℕ} (c : Context X) (h : Bounds X set142 set216) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact node111 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node112 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node108 {X : Finset ℕ} (c : Context X) (h : Bounds X set142 set217) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node109 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node110 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node106 {X : Finset ℕ} (c : Context X) (h : Bounds X set142 set218) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact node107 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node108 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node104 {X : Finset ℕ} (c : Context X) (h : Bounds X set142 set219) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact node105 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node106 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node114 {X : Finset ℕ} (c : Context X) (h : Bounds X set157 set209) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed8039Box
