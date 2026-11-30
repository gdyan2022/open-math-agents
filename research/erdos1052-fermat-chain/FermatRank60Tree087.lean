import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets25
import FermatRank60Context
import FermatRank60Tree000
import FermatRank60Tree069
import FermatRank60Tree076
import FermatRank60Tree081
import FermatRank60Tree085
import FermatRank60Tree086

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2759 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set81 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n2760 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2793 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2806 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set595) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2758 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n2759 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2806 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2626 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set599) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n2627 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2758 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2462 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set600) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n2463 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2626 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2807 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set47 FermatRank56Midwindow.set601) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2461 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set47 FermatRank56Midwindow.set603) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact n2462 c (admitChoice h (req 536866807 hp) (FermatRank56Midwindow.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2807 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2808 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set42 FermatRank56Midwindow.set604) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2460 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set42 FermatRank56Midwindow.set605) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n2461 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2808 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2809 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set35 FermatRank56Midwindow.set602) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2459 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set35 FermatRank56Midwindow.set605) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n2460 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2809 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2810 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set765) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2458 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set766) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n2459 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2810 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2228 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set767) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n2229 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2458 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2812 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set29 FermatRank56Midwindow.set661) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2813 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set877) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2811 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n2812 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2813 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2227 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set879) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact n2228 c (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2811 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2814 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set880) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2226 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set881) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact n2227 c (admitChoice h (req 67108351 hp) (FermatRank56Midwindow.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2814 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2815 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set882) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2225 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n2226 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2815 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n21 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1025) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact n22 c (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2225 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n19 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact n20 c (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n21 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2828 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set107 FermatRank56Midwindow.set499) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2830 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set126 FermatRank56Midwindow.set503) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2832 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set143 FermatRank56Midwindow.set415) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2835 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra44 FermatRank56Midwindow.set500) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2838 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra88 FermatNineWindowBoxes.extra178) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2839 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra174) : False:=by
  exact c.finish FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra174 h 404616347647 34 4209455445149005393817331367808476116222654808127477634861910582434825695123260571648 2104727722635559906068627538647641226379926853145856777198038085831567676814314837051 [1172027735203,1243496354207,1329643661556,1435509412307]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2837 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra178) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2838 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2839 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2840 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatNineWindowBoxes.extra201) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2840
