import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Tree10
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n164 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set167 FermatFixed8039Box.set179) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 532373602687∈X
  · exact n165 c (admitChoice h (req 532373602687 hp) (FermatFixed8039Box.kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n166 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set247) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n163 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set248) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n164 c (admitChoice h (req 404616347647 hp) (FermatFixed8039Box.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n167 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n161 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set249) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact n162 c (admitChoice h (req 119723583487 hp) (FermatFixed8039Box.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n159 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set250) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n160 c (admitChoice h (req 88114671487 hp) (FermatFixed8039Box.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n161 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n157 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set251) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n158 c (admitChoice h (req 59860992511 hp) (FermatFixed8039Box.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n159 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n155 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set252) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n156 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n157 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n153 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set309) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n154 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n155 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n151 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set310) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n152 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n153 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n149 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set311) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n150 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n151 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n147 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set312) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n148 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n149 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n145 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set88 FermatFixed8039Box.set314) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n146 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n147 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
