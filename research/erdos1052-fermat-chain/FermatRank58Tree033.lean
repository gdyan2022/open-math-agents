import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryChildSieveSets33
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Sets06
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets22
import FermatRank58Context
import FermatRank58Tree032

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n564 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatWindowSuccessorSieve.s1327) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n565 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n566 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n562 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatWindowSuccessorSieve.s1329) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n563 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n564 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n560 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatWindowSuccessorSieve.s1330) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n561 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n562 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n558 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatRank56Midwindow.set890) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n559 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n560 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n575 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1314) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1314 h 291775741963722 32 10768274503792502605163581534200204809911011620860739417422124732697236816111584128537734746389598215077888 5384137251896269755580027219875759461784164001784922098275982374871420657547416152328884626933997537254971 [9336823742839117,4470866643278319306732994104842]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n577 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s367 FermatWindowSuccessorSieve.s805) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s367 FermatWindowSuccessorSieve.s805 h 106192298864844 32 2692068625948125651290895383550051202477752905215184854355531183174309204027896032134433686597399553769472 1346034312974075501087333428109919030454198842141495669039324658812577686295098641391981014755138983611137 [3398153563675010,373584681754473816366251200692]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n579 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s816) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s816 h 106190895380872 32 41077707305116663380293203484345263709682508929675061864555834704197833313413940920020045266683953152 20538853652558525104596860327943363550140471866048215175171415758678196190902338793982257849275224597 [3398108652187932,3183698314439584887733227220898]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n581 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1024) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s389 FermatWindowSuccessorSieve.s1024 h 51791489393023 32 41077707305116663380293203484345263709682508929675061864555834704197833313413940920020045266683953152 20538853652558739969829947007859147117295644959501584575250703946944069599110701543507877328615281557 [1609786976164756,54365460869973883]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n582 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1286) : False:=by
  exact c.finish FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1286 h 51791489393023 33 5134713413139582922536650435543157963710313616209382733069479338024729164176742615002505658335494144 2567356706569899403516531647839957735164579214206286235200917196818039925458852289501952219255373411 [784889815846542,1407464093899865,9043873592505775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n580 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1315) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n581 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n582 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n578 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1316) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n579 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n580 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n576 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1317) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n577 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n578 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n574 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set352 FermatRank56Midwindow.set831) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n575 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n576 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n583 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set835) : False:=by
  exact c.finish FermatRank56Midwindow.set255 FermatRank56Midwindow.set835 h 25895446249471 34 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [197280216676382,246771667251409,336452419143309,548738582860098]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n573 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set836) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n574 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n583 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n557 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set892) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473935649833∈X
  · exact n558 c (admitChoice h (req 6473935649833 hp) (FermatRank56Midwindow.kill6473935649833 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n573 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n557
