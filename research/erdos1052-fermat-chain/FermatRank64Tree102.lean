import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets14
import FermatRank60Sets18
import FermatRank62Sets08
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets16
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank64Extra376
import FermatRank64Extra378
import FermatRank64Extra379
import FermatRank64Extra381
import FermatRank64Extra382
import FermatRank64Extra383
import FermatRank64NineGate

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3318 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab284 FermatRank60Midwindow.lab1147) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3320 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab365 FermatRank60Midwindow.lab862) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3322 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab407 FermatRank60Midwindow.lab1497) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3327 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1082 FermatRank60Midwindow.lab1082) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3328 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1331 FermatRank62Midwindow.lab1331) : False:=by
  exact c.completeState row3328 (by simpa only [same3328] using h) (close3328)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3326 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1331 FermatRank60Midwindow.lab1082) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3327 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3328 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3330 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1566 FermatRank62Midwindow.lab1566) : False:=by
  exact c.completeState row3330 (by simpa only [same3330] using h) (close3330)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3331 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab538 FermatRank60Midwindow.lab538) : False:=by
  exact c.completeState row3331 (by simpa only [same3331] using h) (close3331)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3329 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab538 FermatRank62Midwindow.lab1566) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3330 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3331 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3325 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab538 FermatRank60Midwindow.lab1082) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3326 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3329 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3334 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1056 FermatRank60Midwindow.lab1056) : False:=by
  exact c.completeState row3334 (by simpa only [same3334] using h) (close3334)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3335 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1089 FermatRank62Midwindow.lab1089) : False:=by
  exact c.completeState row3335 (by simpa only [same3335] using h) (close3335)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3333 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1089 FermatRank60Midwindow.lab1056) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3334 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3335 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3337 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1538 FermatRank62Midwindow.lab1538) : False:=by
  exact c.completeState row3337 (by simpa only [same3337] using h) (close3337)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3338 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab495 FermatRank60Midwindow.lab495) : False:=by
  exact c.completeState row3338 (by simpa only [same3338] using h) (close3338)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3336 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab495 FermatRank62Midwindow.lab1538) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3337 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3338 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3332 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab495 FermatRank60Midwindow.lab1056) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3333 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3336 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3324 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab495 FermatRank60Midwindow.lab1082) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n3325 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3332 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3342 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1384 FermatRank62Midwindow.lab1384) : False:=by
  exact c.completeState row3342 (by simpa only [same3342] using h) (close3342)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3343 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab654 FermatRank62Midwindow.lab654) : False:=by
  exact c.completeState row3343 (by simpa only [same3343] using h) (close3343)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3341 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab654 FermatRank62Midwindow.lab1384) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3342 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3343 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3346 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1418 FermatRank62Midwindow.lab1418) : False:=by
  exact c.completeState row3346 (by simpa only [same3346] using h) (close3346)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3347 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab688 FermatRank62Midwindow.lab688) : False:=by
  exact c.completeState row3347 (by simpa only [same3347] using h) (close3347)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3345 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab688 FermatRank62Midwindow.lab1418) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3346 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3347 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3349 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1169 FermatRank62Midwindow.lab1169) : False:=by
  exact c.completeState row3349 (by simpa only [same3349] using h) (close3349)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3350 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab522 FermatRank60Midwindow.lab522) : False:=by
  exact c.completeState row3350 (by simpa only [same3350] using h) (close3350)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3348 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab522 FermatRank62Midwindow.lab1169) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3349 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3350 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3344 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab522 FermatRank62Midwindow.lab1418) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n3345 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3348 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3340 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab522 FermatRank60Midwindow.lab911) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n3341 c card cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3344 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3353 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab887 FermatRank60Midwindow.lab887) : False:=by
  exact c.completeState row3353 (by simpa only [same3353] using h) (close3353)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3354 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab547 FermatRank60Midwindow.lab547) : False:=by
  exact c.finish FermatRank60Midwindow.lab547 FermatRank60Midwindow.lab547 h 3000000000000001 37 88213704735068181341500059928168077802791007198091177307522045810255763997586097180981123042423588577918058496 44106852367534196865452314210940580643458775910231590771527246572644808591232336934877745349548641959290409021 [15367560739805875,17354953745176119,20103361612510793,24153404933619588,30716656089959409,43184747784481320,76042078291480480,403574633959712081]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3352 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab547 FermatRank60Midwindow.lab887) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3353 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3354 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3352
