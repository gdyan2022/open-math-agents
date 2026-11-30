import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets13
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets23
import FermatRank60Context
import FermatRank60Tree007

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n285 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set238 FermatRank56Midwindow.set815) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n287 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set256 FermatRank56Midwindow.set888) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n289 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set294 FermatRank56Midwindow.set437) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set303 FermatRank56Midwindow.set436) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n292 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set218 FermatRank56Midwindow.set885) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n290 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set218 FermatRank56Midwindow.set886) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:119723583487∈X
  · exact n291 c (admitChoice h (req 119723583487 hp) (FermatRank56Midwindow.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n292 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n288 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set218 FermatRank56Midwindow.set887) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n289 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n290 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n286 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set218 FermatRank56Midwindow.set888) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n287 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n288 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n284 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set218 FermatRank56Midwindow.set889) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n285 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n286 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n295 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set259 FermatRank56Midwindow.set862) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n297 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set281 FermatRank56Midwindow.set662) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n299 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set295 FermatRank56Midwindow.set620) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n300 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set230 FermatRank56Midwindow.set857) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n298 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set230 FermatRank56Midwindow.set858) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n299 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n300 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set230 FermatRank56Midwindow.set861) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n297 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n298 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set230 FermatRank56Midwindow.set862) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n295 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n296 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n303 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set283 FermatRank56Midwindow.set541) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n305 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set297 FermatRank56Midwindow.set619) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n307 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set304 FermatRank56Midwindow.set508) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n309 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set311 FermatRank56Midwindow.set853) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set242 FermatRank56Midwindow.set907) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set242 FermatRank56Midwindow.set908) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n309 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n310 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set242 FermatRank56Midwindow.set909) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:119723583487∈X
  · exact n307 c (admitChoice h (req 119723583487 hp) (FermatRank56Midwindow.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n304 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set242 FermatRank56Midwindow.set910) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n305 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n306 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n302 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set242 FermatRank56Midwindow.set912) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n303 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n304 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set279 FermatRank56Midwindow.set540) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n313 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set906) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n311 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set911) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n312 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n313 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n301 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set912) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n302 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n311 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set919) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n294 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n301 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n283 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set920) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact n284 c (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n293 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n281 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set152 FermatRank56Midwindow.set922) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n282 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n283 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n281
