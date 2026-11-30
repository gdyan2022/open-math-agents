import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree15
import BinaryFixed8039Tree16

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node219 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set301) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact node220 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node225 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node211 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set302) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node212 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node219 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node209 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set305) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node210 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node211 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node207 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set307) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node208 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node209 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node233 {X : Finset ℕ} (c : Context X) (h : Bounds X set101 set221) : goalBox X := by
  exact c.fail set101 h.lower 1442678904246007129130217933169996634069052021041439887650920215860616364032 721339452187868967288992356376539405124202689664088368405914662845720261709 30 255 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node235 {X : Finset ℕ} (c : Context X) (h : Bounds X set105 set297) : goalBox X := by
  exact c.fail set105 h.lower 90167431515375445570638620823124789629315751315089992978182513491288522752 45083715765056998183965698996231486750781511569813016331943792396581836507 30 251 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node236 {X : Finset ℕ} (c : Context X) (h : Bounds X set92 set296) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node234 {X : Finset ℕ} (c : Context X) (h : Bounds X set92 set297) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact node235 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node236 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node232 {X : Finset ℕ} (c : Context X) (h : Bounds X set92 set299) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node233 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node234 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node237 {X : Finset ℕ} (c : Context X) (h : Bounds X set82 set303) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node231 {X : Finset ℕ} (c : Context X) (h : Bounds X set82 set306) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node232 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node237 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node238 {X : Finset ℕ} (c : Context X) (h : Bounds X set65 set304) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed8039Box
