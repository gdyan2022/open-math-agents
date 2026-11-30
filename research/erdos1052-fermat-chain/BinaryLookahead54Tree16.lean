import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree09
import BinaryLookahead54Tree10
import BinaryLookahead54Tree11
import BinaryLookahead54Tree15
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n217 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set107 FermatFixed8039Box.set348) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n218 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n219 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n211 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set107 FermatFixed8039Box.set354) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n212 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n220 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set352) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n210 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set354) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n211 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n220 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n168 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set355) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n169 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n210 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n144 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set357) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n145 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n168 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n142 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set360) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n143 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n144 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n140 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set362) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n141 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n142 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n138 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set364) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n139 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n140 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n136 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set57 FermatFixed8039Box.set366) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n137 c (admitChoice h (req 1108813087 hp) (FermatFixed8039Box.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n138 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n223 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set69 FermatFixed8039Box.set281) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n225 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set75 FermatFixed8039Box.set284) : False := by
  exact upper_fail h c.high (by decide +kernel)

end FermatFixed8039FiftyFour
