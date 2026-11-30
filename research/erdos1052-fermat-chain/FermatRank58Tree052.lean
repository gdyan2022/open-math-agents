import BinaryNineWindowSets00
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets12
import BinaryRank56Sets15
import FermatRank58Context
import FermatRank58Tree051

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n852 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra159) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n853 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n854 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n850 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra160) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n851 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n852 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n857 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra4 FermatNineWindowBoxes.extra191) : False:=by
  exact c.finish FermatNineWindowBoxes.extra4 FermatNineWindowBoxes.extra191 h 12644257663 34 239279839044513971306135509155892357070038929585250436665655262370070528 119639919555411064470372942667744969338506378851900703733478203662291839 [122692513560,166642900487,269041057111,777845558161]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n849 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra4 FermatRank56Midwindow.set488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n850 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n857 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n858 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set97 FermatNineWindowBoxes.extra192) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n848 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set97 FermatRank56Midwindow.set488) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n849 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n858 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n859 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set493) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n847 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set495) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n848 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n859 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n801 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set68 FermatRank56Midwindow.set496) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n802 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n847 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n865 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra231) : False:=by
  exact c.finish FermatNineWindowBoxes.extra20 FermatNineWindowBoxes.extra231 h 59446973893 32 8221467216672607693495558464371041440354300859671897359694898371174415810546368512 4110733608405453432322004251962104310313926218792005701837906401102823309102996343 [1902303164605,1179924628188321874704857]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n867 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra38 FermatNineWindowBoxes.extra238) : False:=by
  exact c.finish FermatNineWindowBoxes.extra38 FermatNineWindowBoxes.extra238 h 34360131583 32 1103483488213140869956850514082785163011071622021769497113240687721794947022392019294093312 551741744127372326699283929395465589158187419822459870730563740842962970552245403625840361 [848756259719,3605184299858]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n868 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra237) : False:=by
  exact c.finish FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra237 h 34360131583 33 64230212630254747605434050502898761252767975466186698122616393524800123519893504 32115106318207501482115063310276265454428060893393883817926867518115973162737943 [344076161384,479002470354,822237468964]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n866 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n867 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n868 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n864 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra14 FermatNineWindowBoxes.extra239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n865 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n866 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n869 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra6 FermatNineWindowBoxes.extra243) : False:=by
  exact c.finish FermatNineWindowBoxes.extra6 FermatNineWindowBoxes.extra243 h 12644257663 34 1960150531929160998700990310757408485497069563787435855792736618798831894528 980075266251067570030741353475956117449297879552089833103624667687124607183 [116314355734,154766809879,238562552775,563130133239]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n863 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra6 FermatRank56Midwindow.set633) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n864 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n869 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n863
