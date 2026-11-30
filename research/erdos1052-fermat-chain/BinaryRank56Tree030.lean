import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Tree029

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n396 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set336 set826) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n398 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set346 set822) : False := by
  exact c.close set346 set822 h 7674622441183 31 207911941618482981961527007218154783748876455908539914468972016095095893674883402767116795904 103955970809243291631187681382240381924194553389094313702783054368597842929389758925616583513 [1789706126083904] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n400 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set350 set819) : False := by
  exact c.close set350 set819 h 25895446249471 31 19586779471238444784229453054452057434922459231800315188220162850988981068869147244483296886784 9793389735619628710286329283320494125990695806978488498080078369626366448997649890241364743529 [747185587606511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set820) : False := by
  exact c.close set237 set820 h 25895446249471 32 396560557591405834124616636692342345712426101510124043405479461851302897786871724638208 198280278795736979352311155056170325734924725656122638893749115232872419274884063338129 [186275465358764,232782077989343,317275874550799] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set821) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7674622441183∈X
  · exact n400 c (admitChoice h (req 7674622441183 hp) (kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n401 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n397 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set823) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 6473861562367∈X
  · exact n398 c (admitChoice h (req 6473861562367 hp) (kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n399 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n395 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set826) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4764716586241∈X
  · exact n396 c (admitChoice h (req 4764716586241 hp) (kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n393 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set827) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact n394 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n395 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n391 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set828) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3236980172827∈X
  · exact n392 c (admitChoice h (req 3236980172827 hp) (kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n393 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n389 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set829) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n390 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n391 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n387 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set830) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n388 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n389 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n385 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set237 set847) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n386 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n387 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
