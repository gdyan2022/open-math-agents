import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Context
import BinaryRank56Sets06
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Tree031

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n427 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set363 set480) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n429 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set364 set506) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n431 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set365 set816) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n432 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set817) : False := by
  exact c.close set348 set817 h 61298357828293 31 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929731436758005024984922021298284555099374298877604241243875237827189299690257440991667 [1734132390180702,19197251000794320] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n430 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set818) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 51791489393023∈X
  · exact n431 c (admitChoice h (req 51791489393023 hp) (kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n432 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n428 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set837) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 45114726186247∈X
  · exact n429 c (admitChoice h (req 45114726186247 hp) (kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n430 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n426 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set838) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 30649354287367∈X
  · exact n427 c (admitChoice h (req 30649354287367 hp) (kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n428 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n424 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set839) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 30649237372927∈X
  · exact n425 c (admitChoice h (req 30649237372927 hp) (kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n426 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n422 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set348 set840) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7674622441183∈X
  · exact n423 c (admitChoice h (req 7674622441183 hp) (kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n424 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n434 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set349 set890) : False := by
  exact c.close set349 set890 h 7674622441183 31 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317908216418961800731013255070401100955040381426963960967741829336132028988557194439 [1733960926233412] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set352 set831) : False := by
  exact c.close set352 set831 h 25895446249471 31 5134713413139582922536650435543157963710313616209382733069479338024729164176742615002505658335494144 2567356706569899403516531647839957735164579214206286235200917196818039925458852289501952219255373411 [737320736098267,8753272258911672] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set255 set835) : False := by
  exact c.close set255 set835 h 25895446249471 32 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [185675498048359,231815808630111,315424142946852] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
