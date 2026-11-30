import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets16
import BinaryRank56Sets24
import BinaryRank56Sets25
import BinaryRank56Tree001
import BinaryRank56Tree009
import BinaryRank56Tree013

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n193 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set988) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n189 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set990) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n190 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n193 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n139 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set991) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n140 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n189 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n43 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set992) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n44 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n139 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n41 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set993) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n42 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n43 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n39 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set994) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n40 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n41 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n37 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set995) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n38 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n39 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n35 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set1004) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n36 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n37 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n33 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set43 set1006) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n34 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n35 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n197 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set65 set668) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n199 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set71 set980) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n201 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set82 set1012) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
