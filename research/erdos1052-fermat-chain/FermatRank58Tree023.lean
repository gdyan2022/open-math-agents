import BinaryChildSieveClash01
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets06
import BinaryRank56Sets18
import FermatRank58Context
import FermatRank58Sets02
import FermatRank58Tree015
import FermatRank58Tree016
import FermatRank58Tree020
import FermatRank58Tree021
import FermatRank58Tree022

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n413 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 lab87) : False:=by
  exact c.finish FermatRank56Midwindow.set252 lab87 h 152470918411831 36 184665717475723768011341977902660291810514574810532902181598355833705497362432 92332858737866967895091935493785890347061214998559155840419048635378098241021 [653826753364815,721622264147309,810620043800015,932609788284850,1110111003013487,1392174821692236,1909770886901145]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n411 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 lab90) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n412 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n413 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n409 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set726) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n410 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n411 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n404 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n409 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n393 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n394 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n403 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n367 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set730) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n368 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n393 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n297 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set731) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n298 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n367 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n295 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set732) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n296 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n297 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set734) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n294 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n295 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set735) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6269183097343∈X
  · exact n292 c (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n293 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n289 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set738) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n290 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n291 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n287 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set741) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n288 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n289 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n285 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set742) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n286 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n287 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n283 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set743) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n284 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n285 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n281 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set744) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:532373602687∈X
  · exact n282 c (admitChoice h (req 532373602687 hp) (FermatRank56Midwindow.kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n283 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n279 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n280 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n281 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n279
