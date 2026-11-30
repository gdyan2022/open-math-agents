import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import FermatRank58Context
import FermatRank58Tree067

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1110 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set143 FermatRank56Midwindow.set415) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1113 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra44 FermatRank56Midwindow.set500) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1115 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra178) : False:=by
  exact c.finish FermatNineWindowBoxes.extra57 FermatNineWindowBoxes.extra178 h 34471403976 32 4209455445149005393817331367808476116222654808127477634861910582434825695123260571648 2104727722635559906068627538647641226379926853145856777198038085831567676814314837051 [1103084927250,87617462816084188694165]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1116 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatNineWindowBoxes.extra201) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1114 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatNineWindowBoxes.extra209) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n1115 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1116 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1112 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra21 FermatRank56Midwindow.set500) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1113 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1114 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1118 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra32 FermatNineWindowBoxes.extra210) : False:=by
  exact c.finish FermatNineWindowBoxes.extra32 FermatNineWindowBoxes.extra210 h 34360131583 33 68968770377182591623651611463016024807221032040062625438986258460257792895323282021023744 34484385190660821345206550282235025282601590347645345899301294290725858256008251473469813 [549877106098,1035266609026,17161063838096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1119 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatNineWindowBoxes.extra208) : False:=by
  exact c.finish FermatRank56Midwindow.set91 FermatNineWindowBoxes.extra208 h 34360131583 34 4014449544095044511620837562378383747313170250060536990034018118319345183490048 2007224772284816734405079805955724594595911283492678617945077730937292634119819 [287598947357,370301027418,533216136284,1002921731868]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1117 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatNineWindowBoxes.extra210) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1118 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1119 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1111 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set500) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1112 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1117 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1109 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set501) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1110 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1111 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1107 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set503) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1108 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1109 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1105 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set91 FermatRank56Midwindow.set505) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1106 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1107 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1123 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra13 FermatNineWindowBoxes.extra155) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1125 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra23 FermatNineWindowBoxes.extra206) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1127 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra33 FermatNineWindowBoxes.extra204) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1127
