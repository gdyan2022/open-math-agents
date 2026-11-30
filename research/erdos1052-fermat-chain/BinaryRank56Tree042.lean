import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets11
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25
import BinaryRank56Tree027
import BinaryRank56Tree028
import BinaryRank56Tree040
import BinaryRank56Tree041

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n514 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set156 set927) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n515 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n528 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n529 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set122 set998) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n513 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set122 set1000) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n514 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n529 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n530 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set79 set999) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n512 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set79 set1000) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n513 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n530 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n531 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set48 set997) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n511 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set48 set1000) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n512 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n531 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n363 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set48 set1001) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n364 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n511 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n355 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set48 set1002) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n356 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n363 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n195 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set48 set1014) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n196 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n355 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n537 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set128 set477) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n541 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set214 set475) : False := by
  exact c.close set214 set475 h 34360131583 32 12994694631433982075512500259453020155477634707334499716332453745674419006129106108807118848 6497347316098782016654502571588470903423952474363105978368001637902293962484483121641618173 [544578383478,1045264787804,54145801136713] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
