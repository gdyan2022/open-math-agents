import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets13
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Tree025

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n341 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set227 set957) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set227 set958) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n340 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n341 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n346 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set292 set533) : False := by
  exact c.close set292 set533 h 404616347647 31 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689499231690905551789207569769414039997644235975583481702994948005856387480612982306727 [7161375724017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n347 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set277 set869) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n345 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set277 set870) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n346 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n347 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n348 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set263 set864) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n344 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set263 set875) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n345 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n348 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n349 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set235 set874) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n343 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set235 set875) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n344 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n349 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n350 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set208 set962) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n342 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set208 set970) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n343 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n350 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set208 set972) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n339 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n342 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
