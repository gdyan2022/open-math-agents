import BinaryFixed8039Clash0
import BinaryFixed8039Sets0
import BinaryFixed8039Sets5
import BinaryLookahead54Tree00
import BinaryLookahead54Tree31
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n0 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set0 FermatFixed8039Box.set442) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 63463∈X
  · exact n1 c (admitChoice h (req 63463 hp) (FermatFixed8039Box.kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
