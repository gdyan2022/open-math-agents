import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Tree001
import BinaryRank56Tree002
import BinaryRank56Tree007
import BinaryRank56Tree008

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n59 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set184 set966) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n60 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n115 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n137 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set216 set936) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n138 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set963) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n136 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set965) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n137 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n138 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n58 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set966) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n59 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n136 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n48 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set985) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n49 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n58 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n46 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set986) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n47 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n48 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n44 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set94 set987) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n45 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n46 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n142 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set165 set528) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n144 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set191 set922) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n147 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set238 set815) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n149 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set256 set888) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
