import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n143 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set80 FermatFixed8039Box.set360) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n146 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set99 FermatFixed8039Box.set232) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n148 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set110 FermatFixed8039Box.set312) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set117 FermatFixed8039Box.set311) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set125 FermatFixed8039Box.set289) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n154 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set135 FermatFixed8039Box.set288) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n156 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set141 FermatFixed8039Box.set252) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set156 FermatFixed8039Box.set246) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n160 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set160 FermatFixed8039Box.set177) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n162 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set164 FermatFixed8039Box.set231) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n165 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set170 FermatFixed8039Box.set176) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n166 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set167 FermatFixed8039Box.set178) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
