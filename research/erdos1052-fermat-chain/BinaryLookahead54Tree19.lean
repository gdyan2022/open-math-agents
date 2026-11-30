import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Tree17
import BinaryLookahead54Tree18
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n255 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set294) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n251 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set300) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n252 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n255 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n245 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set301) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n246 c (admitChoice h (req 16636960663 hp) (FermatFixed8039Box.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n251 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n235 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set302) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n236 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n245 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n233 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set305) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n234 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n235 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n231 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set76 FermatFixed8039Box.set307) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n232 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n233 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n259 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set101 FermatFixed8039Box.set221) : False := by
  exact c.close FermatFixed8039Box.set101 FermatFixed8039Box.set221 h 16636960663 32 1442678904246007129130217933169996634069052021041439887650920215860616364032 721339452187868967288992356376539405124202689664088368405914662845720261709 [355857845641,1039695742270] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n261 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set105 FermatFixed8039Box.set297) : False := by
  exact c.close FermatFixed8039Box.set105 FermatFixed8039Box.set297 h 17180131327 32 90167431515375445570638620823124789629315751315089992978182513491288522752 45083715765056998183965698996231486750781511569813016331943792396581836507 [195769438165,294534538045] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n262 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set92 FermatFixed8039Box.set296) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n260 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set92 FermatFixed8039Box.set297) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n261 c (admitChoice h (req 16636960663 hp) (FermatFixed8039Box.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n262 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n258 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set92 FermatFixed8039Box.set299) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n259 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n260 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n263 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set82 FermatFixed8039Box.set303) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
