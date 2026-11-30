import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets14

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n649 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set147 set577) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n651 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set169 set571) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n654 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set247 set583) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n656 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set269 set545) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n658 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set306 set421) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n659 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set186 set579) : False := by
  exact c.close set186 set579 h 1567295250757 32 14954989940282123206633469322243272316877433099078152291603453898129408 7477494970151398630327078208563714713464836062018371464949791378929571 [23147839200324,41645587740498] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n657 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set186 set580) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 239447164927∈X
  · exact n658 c (admitChoice h (req 239447164927 hp) (kill239447164927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n659 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n655 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set186 set581) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n656 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n657 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n653 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set186 set583) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n654 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n655 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n660 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set582) : False := by
  exact c.close set96 set582 h 34360786951 33 870481700911601041204419675681961836798214788307708580724736 435240850481736170859194865138513426537373061025982893230173 [553791708462,1049653570159,22410071592286] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n652 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set583) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n653 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n660 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n650 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set96 set586) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12644257663∈X
  · exact n651 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n652 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
