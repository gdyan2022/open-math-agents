import BinaryRank56Clash04
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets14
import BinaryRank56Tree055

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n691 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set550) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12644257663∈X
  · exact n692 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n693 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n689 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set553) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n690 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n691 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n687 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set556) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n688 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n689 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n685 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set106 set560) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3741361951∈X
  · exact n686 c (admitChoice h (req 3741361951 hp) (kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n687 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n700 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set135 set405) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n702 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set151 set402) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n703 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set110 set403) : False := by
  exact c.close set110 set403 h 12644257663 32 1825532440030165946763931131695777629965049739729087665484041551872 912766220100377230211866396628232337305671166761763044124372800119 [342444147223,2158983165747] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n701 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set110 set404) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n702 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n703 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n699 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set110 set405) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n700 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n701 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n706 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set158 set544) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n707 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set125 set551) : False := by
  exact c.close set125 set551 h 12644257663 32 245022555181582306617482761375633773639719863895296447145630988666952220672 122511277606460486674184572724638140132313336944746390047601810180660163679 [250193214476,635065450152] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n705 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set125 set554) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n706 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n707 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
