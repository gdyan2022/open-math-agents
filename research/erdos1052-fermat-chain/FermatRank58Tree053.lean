import BinaryNineWindowSets06
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Sets16
import FermatRank58Context
import FermatRank58Tree048
import FermatRank58Tree052

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n870 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set101 FermatNineWindowBoxes.extra244) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n862 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set101 FermatRank56Midwindow.set633) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n863 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n870 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n871 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set80 FermatRank56Midwindow.set639) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n861 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set80 FermatRank56Midwindow.set642) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n862 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n871 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n872 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set50 FermatRank56Midwindow.set640) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n860 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set50 FermatRank56Midwindow.set642) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n861 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n872 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n800 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set50 FermatRank56Midwindow.set644) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n801 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n860 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n732 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set50 FermatRank56Midwindow.set645) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n733 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n800 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n873 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set45 FermatRank56Midwindow.set648) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n731 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set45 FermatRank56Midwindow.set649) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact n732 c (admitChoice h (req 536866807 hp) (FermatRank56Midwindow.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n873 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n874 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set39 FermatRank56Midwindow.set647) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n730 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set39 FermatRank56Midwindow.set650) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n731 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n874 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n875 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set31 FermatRank56Midwindow.set646) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n729 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set31 FermatRank56Midwindow.set650) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n730 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n875 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n882 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set73 FermatRank56Midwindow.set561) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n884 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set84 FermatRank56Midwindow.set598) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n884
