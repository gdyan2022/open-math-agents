import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Tree009

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n151 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set294 set437) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n153 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set303 set436) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n154 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set218 set885) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set218 set886) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact n153 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n154 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set218 set887) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n151 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n152 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n148 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set218 set888) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n149 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n150 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n146 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set218 set889) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n147 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n157 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set259 set862) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n159 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set281 set662) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n161 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set295 set620) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n162 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set230 set857) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n160 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set230 set858) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n161 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n162 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
