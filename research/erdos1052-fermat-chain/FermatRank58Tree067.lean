import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Sets00
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets25
import FermatRank58Context
import FermatRank58Tree000
import FermatRank58Tree044
import FermatRank58Tree053
import FermatRank58Tree066

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n877 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set35 FermatRank56Midwindow.set605) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n878 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1087 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1088 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set765) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n876 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set766) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n877 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1088 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n728 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set25 FermatRank56Midwindow.set767) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n729 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n876 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1090 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set29 FermatRank56Midwindow.set661) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1091 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set877) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1089 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n1090 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1091 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n727 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set22 FermatRank56Midwindow.set879) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact n728 c (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1089 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1092 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set880) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n726 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set17 FermatRank56Midwindow.set881) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact n727 c (admitChoice h (req 67108351 hp) (FermatRank56Midwindow.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1092 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1093 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set882) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n725 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n726 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1093 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n21 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1025) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact n22 c (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n725 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n19 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set12 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact n20 c (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n21 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1106 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set107 FermatRank56Midwindow.set499) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1108 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set126 FermatRank56Midwindow.set503) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1108
