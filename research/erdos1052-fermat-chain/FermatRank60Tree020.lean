import BinaryChildSieveClash01
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets06
import BinaryRank56Sets09
import BinaryRank56Sets11
import BinaryRank56Sets18
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree011
import FermatRank60Tree014
import FermatRank60Tree017
import FermatRank60Tree019

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n679 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab17 FermatRank58Midwindow.lab77) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n680 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n683 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n688 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab223 lab1224) : False:=by
  exact c.finish lab223 lab1224 h 200613794127871 35 328621658440933307042345627874762109677460071437400494916446677633582666507311527360160362133471625216 164310829220471303099915406160566487903965130495378806510837090168812449200465780041622690655635433189 [1236860227795664,1458429048444647,1800518530271167,2398198096142385,3708733164062183,8891662453708345]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n689 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab172 lab1306) : False:=by
  exact c.finish lab172 lab1306 h 200613794127871 36 160459794160611966329270326110723686365947300506543210408421229313272786380523206718828301822984192 80229897080308734343407630233258259560498190168136220024190129547145818388465666534697849439335667 [1049832284181587,1194274735640382,1397923575060440,1706565362531019,2229594871116504,3309250134753057,6844659728259136]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n687 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab172 FermatRank58Midwindow.lab88) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n688 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n689 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n691 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab206 lab1220) : False:=by
  exact c.finish lab206 lab1220 h 200613794127871 36 26613540689384027602589460296992893185298054556705659622165000660320762450146350845402879623168 13306770344692477623219477112031464411434237960284004853045581599166709174355122624208826330709 [1032818215029981,1171689959465656,1366192606806113,1658126544155038,2145163609062339,3121043632594049,6063211505257820]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n692 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set372 lab1302) : False:=by
  exact c.finish FermatRank56Midwindow.set372 lab1302 h 200613794127871 37 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369412783427579407827916232279471144794538455544932182025046271626571080498676227 [905756759085251,1003760833307005,1133404450673247,1312958631161986,1578115951582997,2009254009902347,2833221900843475,5036172562356300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n690 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set372 lab1309) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n691 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n692 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n686 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank58Midwindow.lab88) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n687 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n690 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n678 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank58Midwindow.lab92) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n679 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n686 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n674 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set372 FermatRank56Midwindow.set728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n675 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n678 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n694 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab6 FermatRank58Midwindow.lab69) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n696 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab10 FermatRank58Midwindow.lab76) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n697 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank58Midwindow.lab87) : False:=by
  exact c.finish FermatRank56Midwindow.set252 FermatRank58Midwindow.lab87 h 152470918411831 38 184665717475723768011341977902660291810514574810532902181598355833705497362432 92332858737866967895091935493785890347061214998559155840419048635378098241021 [690150461885083,762857822098584,858303575788252,989131593635447,1179492940701830,1481992552123993,2037088946027888,3387954875029591,11576597228236685]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n695 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank58Midwindow.lab90) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n696 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n697 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n693 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set726) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n694 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n695 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n673 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n674 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n693 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n607 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n608 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n673 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n515 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set730) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n516 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n607 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set731) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n402 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n515 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set732) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n400 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n401 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n397 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set734) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n398 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n399 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n395 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set735) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n396 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n393 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set738) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n394 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n395 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n391 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set741) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n392 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n393 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n389 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set742) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n390 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n391 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n387 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set743) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n388 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n389 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n385 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set744) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:532373602687∈X
  · exact n386 c (admitChoice h (req 532373602687 hp) (FermatRank56Midwindow.kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n387 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n383 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n384 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n385 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n381 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set750) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n382 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n383 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n705 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab14 FermatRank56Midwindow.set453) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n707 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab27 lab885) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n709 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab78 lab747) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n709
