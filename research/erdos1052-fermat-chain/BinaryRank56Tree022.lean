import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Context
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Tree020
import BinaryRank56Tree021

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set359 set711) : False := by
  exact c.close set359 set711 h 200613794127871 33 387272078735649051532521851642519836291004261593058696875943355133367151204618993664 193636039367827709845454605914417110603931693584549407974896098455357162413906598181 [2006856271609531,2792582608169623,4788218031334948,20140679696744426] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set359 set714) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 166840907614207∈X
  · exact n307 c (admitChoice h (req 166840907614207 hp) (kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n298 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set359 set718) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 103581759832063∈X
  · exact n299 c (admitChoice h (req 103581759832063 hp) (kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n306 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n282 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set359 set722) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 70369817919487∈X
  · exact n283 c (admitChoice h (req 70369817919487 hp) (kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n298 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n264 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set359 set724) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 70368206127103∈X
  · exact n265 c (admitChoice h (req 70368206127103 hp) (kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n282 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n313 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set383 set702) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n314 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set378 set717) : False := by
  exact c.close set378 set717 h 166840907614207 31 7144126939792019525594748762046559193845262751673625864838462047336209648415708755374770265553146740736 3572063469896035948653406103770363270122237590662018764249367850411970684142165900888983511087215369091 [4228770196881435,22438250793867419] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set378 set725) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 103581759832063∈X
  · exact n313 c (admitChoice h (req 103581759832063 hp) (kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n314 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n315 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set370 set721) : False := by
  exact c.close set370 set721 h 103581759832063 32 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1485513386924225,2607854782134103,13435108402030079] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n311 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set370 set725) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 70369817919487∈X
  · exact n312 c (admitChoice h (req 70369817919487 hp) (kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n315 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n317 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set375 set723) : False := by
  exact c.close set375 set723 h 103581759832063 32 54505363005005031780965795608875726271402456296338087958057114008607556521726293604849016308236288 27252681502503102959568390718039400132293301892323579767212481023988594510722467660724350880737179 [1485490940726133,2607783375359809,13433150260920843] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n318 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set366 set719) : False := by
  exact c.close set366 set719 h 103581759832063 33 774555976077216549386196429171625442840684396118905267857626332561507659561069182976 387277988038622120786527734502952780414034026658967646549916373958250276094547695717 [923016565670946,1226141567845339,1885195379781159,4418451168403240] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
