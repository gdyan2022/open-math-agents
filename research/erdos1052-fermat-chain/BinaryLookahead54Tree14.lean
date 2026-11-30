import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Clash0
import BinaryLookahead54Sets0
import BinaryLookahead54Tree12
import BinaryLookahead54Tree13
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n195 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra35) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4764716586241∈X
  · exact n196 c (admitChoice h (req 4764716586241 hp) (kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n193 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra36) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398180729727∈X
  · exact n194 c (admitChoice h (req 4398180729727 hp) (kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n195 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n191 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra37) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact n192 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n193 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n189 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra38) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3236980172827∈X
  · exact n190 c (admitChoice h (req 3236980172827 hp) (kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n191 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n187 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra39) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 532373602687∈X
  · exact n188 c (admitChoice h (req 532373602687 hp) (FermatFixed8039Box.kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n189 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n185 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 extra40) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n186 c (admitChoice h (req 404616347647 hp) (FermatFixed8039Box.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n187 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n183 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set147 FermatFixed8039Box.set240) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n184 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n185 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n205 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set153 FermatFixed8039Box.set230) : False := by
  exact c.close FermatFixed8039Box.set153 FermatFixed8039Box.set230 h 404616347647 32 171978103047468310974408770662230475970283487409955431622942981619712 85989051524061445921068245841661286127256441295216288634281750583583 [8407363503678,23226014444114] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set118 FermatFixed8039Box.set235) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n204 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set118 FermatFixed8039Box.set237) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n205 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n206 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n182 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set118 FermatFixed8039Box.set240) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n183 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set118 FermatFixed8039Box.set243) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n181 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n182 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
