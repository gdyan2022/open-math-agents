import BinaryFixed8039Sets1
import BinaryLookahead54Clash0
import BinaryLookahead54Sets0
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n188 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra14 extra32) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n190 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra15 extra24) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n192 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra16 extra37) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n194 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra17 extra36) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n196 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra18 extra35) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n198 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra19 extra34) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n200 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra20 extra22) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n202 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra21 extra29) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n203 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra28) : False := by
  exact c.close FermatFixed8039Box.set147 extra28 h 25895446249471 32 184665717475723768011341977902660291810514574810532902181598355833705497362432 92332858737866967895091935493785890347061214998559155840419048635378098241021 [581179336324280,1885228618784711] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n201 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra29) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7674622441183∈X
  · exact n202 c (admitChoice h (req 7674622441183 hp) (kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n203 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n199 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra30) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 6473861562367∈X
  · exact n200 c (admitChoice h (req 6473861562367 hp) (kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n201 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n197 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra34) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 6269183097343∈X
  · exact n198 c (admitChoice h (req 6269183097343 hp) (kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n199 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
