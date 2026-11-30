import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Tree009
import BinaryRank56Tree010
import BinaryRank56Tree011

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n175 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set906) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n173 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set911) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n174 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n175 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n163 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set912) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n164 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n173 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n155 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set919) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n156 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n145 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set920) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n146 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n155 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n143 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set922) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n144 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n145 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n141 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set152 set926) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n142 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n143 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set257 set682) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set224 set680) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n179 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set224 set682) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n180 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n181 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n184 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set274 set471) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n185 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set249 set756) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
