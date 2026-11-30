import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets12
import BinaryRank56Sets13
import BinaryRank56Sets15
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Tree010

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set230 set861) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n159 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n160 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n156 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set230 set862) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n157 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n158 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n165 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set283 set541) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set297 set619) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set304 set508) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set311 set853) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n172 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set242 set907) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n170 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set242 set908) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n171 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n172 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n168 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set242 set909) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact n169 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n170 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n166 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set242 set910) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n167 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n168 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n164 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set242 set912) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n165 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n166 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n174 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set279 set540) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
