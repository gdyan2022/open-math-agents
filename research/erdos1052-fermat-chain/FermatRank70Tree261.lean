import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank62Clash00
import FermatRank64Clash00
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets09
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Links0425
import FermatRank70Tree260

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8395 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab397 FermatRank66Midwindow.lab397) : False:=by
  exact _c.completeState row8395 (by simpa only [same8395] using h) (close8395)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8396 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank66Midwindow.lab127) : False:=by
  exact _c.completeState row8396 (by simpa only [same8396] using h) (close8396)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8394 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank66Midwindow.lab397) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8395 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8396 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8391 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8394 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8398 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab231 FermatRank66Midwindow.lab231) : False:=by
  exact _c.completeState row8398 (by simpa only [same8398] using h) (close8398)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8399 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank66Midwindow.lab74) : False:=by
  exact _c.completeState row8399 (by simpa only [same8399] using h) (close8399)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8397 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank66Midwindow.lab231) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8398 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8399 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8389 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8390 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8397 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8403 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab401 FermatRank66Midwindow.lab401) : False:=by
  exact _c.completeState row8403 (by simpa only [same8403] using h) (close8403)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8404 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab303 FermatRank68Midwindow.lab303) : False:=by
  exact _c.completeState row8404 (by simpa only [same8404] using h) (close8404)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8402 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab303 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8403 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8404 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8406 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab427 FermatRank68Midwindow.lab427) : False:=by
  exact _c.completeState row8406 (by simpa only [same8406] using h) (close8406)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8407 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab123 FermatRank66Midwindow.lab123) : False:=by
  exact _c.completeState row8407 (by simpa only [same8407] using h) (close8407)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8405 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab123 FermatRank68Midwindow.lab427) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8406 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8407 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8401 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab123 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8402 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8405 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8409 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab196 FermatRank66Midwindow.lab196) : False:=by
  exact _c.finish FermatRank66Midwindow.lab196 FermatRank66Midwindow.lab196 h 3000000000000001 38 27545652565444776166987370695516449892290620549802612739234541020197537887517542717105401772830876363070690761157219766241329152 13772826282722426109326541361252294085449005918443757558715449029771760997187752489951275063635198895524626014148224740746547293 [13763469710846468,15241400849539110,17189801295691788,19875841720430103,23816222050919679,30157227559106230,42053707935133386,72497936155921634,318251582067797493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8410 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab155) : False:=by
  exact _c.finish FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab155 h 3000000000000001 39 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088767643342824411372327754153000733288775603669337214538296910718895925890963979142030949386827265443 [10891542219344052,11701572513398430,12696916080722199,13949378616077003,15573366056871771,17762978072182969,20876032757342812,25652808164235575,33913381572411459,51656439693829277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8408 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank66Midwindow.lab196) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8409 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8410 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8400 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8401 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8408 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8388 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:802455168387583∈X
  · exact n8389 _c _card _cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8400 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8415 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab795 FermatRank64Midwindow.lab795) : False:=by
  exact _c.completeState row8415 (by simpa only [same8415] using h) (close8415)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8416 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab305 FermatRank68Midwindow.lab305) : False:=by
  exact _c.completeState row8416 (by simpa only [same8416] using h) (close8416)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8414 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab305 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8415 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8416 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8418 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab429 FermatRank68Midwindow.lab429) : False:=by
  exact _c.finish FermatRank68Midwindow.lab429 FermatRank68Midwindow.lab429 h 3000000000000001 37 1515499907584472732767760659894088013416683653754808800647778086216249311060506041346366866642245334084468836032539787264 757749953792238218960928475348887403116178304632573567389457069150365555586869467271224513003173935037915992788035680643 [15133917543877675,17049440770534021,19683125602223772,23532024884858577,29689442861020858,41121968027798490,69688049828799964,269043320637345065]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8419 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab125 FermatRank66Midwindow.lab125) : False:=by
  exact _c.finish FermatRank66Midwindow.lab125 FermatRank66Midwindow.lab125 h 3000000000000001 38 757749953792236366383880329947044006708341826877404400323889043108124655530253020673183433321122667042234418016269893632 378874976896119302631161353033736670032869908213427806787148959860019339714550560697664316377652762854148280493644966017 [12861126222442645,14115096968856233,15734448040335474,17906109150655442,20970737620692707,25621645359797304,33520483889303863,49894832670952379,104176255855980329]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8417 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab125 FermatRank68Midwindow.lab429) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8418 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8419 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8413 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab125 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8414 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8417 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8421 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab228 FermatRank66Midwindow.lab228) : False:=by
  exact _c.finish FermatRank66Midwindow.lab228 FermatRank66Midwindow.lab228 h 3000000000000001 38 110182610261779104667949482782065799569162482199210450956938164080790151550070170868421607091323505452282763044628879064965316608 55091305130889726114703085007499609374535016964655525599682392043455805367339763090382404442907912349000987084513743524267087801 [12046615380932195,13115546014284928,14470928854029138,16245724575855740,18670243194690151,22181200895531058,27719715887189685,37755167703307545,61507383623664557]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8422 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab72) : False:=by
  exact _c.finish FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab72 h 3000000000000001 39 90330833648709817693696061366444111670057991370845365562902574909701902333528163513324669995441754703788091899904 45165416824355088345117042511978460190586020947421771642206884673797185844991471150132231250975650969091516577351 [9813193552489191,10436956767917092,11186444170461603,12103926769958055,13253017230401555,14734084072232805,16715281191323755,19501397314101058,23708014088284851,30793189715535179]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8420 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab228) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8421 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8422 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8412 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8413 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8420 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8426 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab399 FermatRank66Midwindow.lab399) : False:=by
  exact _c.finish FermatRank66Midwindow.lab399 FermatRank66Midwindow.lab399 h 3000000000000001 37 3610463773057977701759368651802732120282316216703728056956949760599331685992699359016439221168488626660401579446399109200783494610944 1805231886528994034037414861586698496298306084801200726763558444809584421574099844044654864910267648320334022871467837586326565837647 [12886657762326979,14185216878657235,15876471945071962,18170287619216344,21458483194256680,26566599049247121,35583648182988662,55777287046651593]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8426
