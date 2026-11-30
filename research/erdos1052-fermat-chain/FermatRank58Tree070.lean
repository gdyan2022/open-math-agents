import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets12
import BinaryRank56Sets16
import FermatRank58Context
import FermatRank58Tree068
import FermatRank58Tree069

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1142 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra11 FermatNineWindowBoxes.extra167) : False:=by
  exact c.finish FermatNineWindowBoxes.extra11 FermatNineWindowBoxes.extra167 h 16636960663 33 263094979771356932158094831325592135647663238678217412715859445420294925290387275776 131547489906022559229280074262952754660238669062884398242281229420671228953194736627 [213382190832,338463347904,900173213948]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1143 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra3 FermatNineWindowBoxes.extra211) : False:=by
  exact c.finish FermatNineWindowBoxes.extra3 FermatNineWindowBoxes.extra211 h 16636960663 34 8029021599467679814394983866137455311513160360053021628291609052133023843090432 4014510801143151502232615147711505002293320905071554666979876009841697418894987 [96851092206,113422623643,138624087037,181570073973]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1141 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra3 FermatRank56Midwindow.set502) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1142 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1143 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1144 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set74 FermatNineWindowBoxes.extra212) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1140 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set74 FermatRank56Midwindow.set502) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1141 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1144 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1120 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set74 FermatRank56Midwindow.set504) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1121 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1140 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1104 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set74 FermatRank56Midwindow.set505) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n1105 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1120 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1149 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra15 FermatNineWindowBoxes.extra234) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1151 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra34 FermatNineWindowBoxes.extra247) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1153 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra53 FermatNineWindowBoxes.extra242) : False:=by
  exact c.finish FermatNineWindowBoxes.extra53 FermatNineWindowBoxes.extra242 h 48082423609 32 68967718013321304372303157130174072688191976376360593569577542982612184188899501205880832 34483859007377834399914255639385334989742731892435985613367308949612543163455077035639477 [1538637555505,162259705220054262188072]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1155 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra72 FermatNineWindowBoxes.extra220) : False:=by
  exact c.finish FermatNineWindowBoxes.extra72 FermatNineWindowBoxes.extra220 h 48081140308 32 18080025216837662028957022641806724871163379107238337133579369682839659891923207735247332442112 9040012608606846784290356772586033110473977808696766383745689524950540438001987113328711976743 [1538596489884,637355659933091220273816]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1156 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra7 FermatNineWindowBoxes.extra219) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1154 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra7 FermatNineWindowBoxes.extra220) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n1155 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1156 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1152 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra7 FermatNineWindowBoxes.extra245) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n1153 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1154 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1150 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra7 FermatNineWindowBoxes.extra247) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1151 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1152 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1148 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra7 FermatRank56Midwindow.set651) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1149 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1150 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1148
