import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets18
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets18
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets05
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank66Extra473
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank66Tree102

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3354 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab659 FermatRank64Midwindow.lab659) : False:=by
  exact _c.finish FermatRank64Midwindow.lab659 FermatRank64Midwindow.lab659 h 3000000000000001 37 557698592390453871208900960249725821910024556171978969789275729779203518123500206292071926266377594103980712713963700224 278849296195228390117761610730985438204386930673181390836030879932046584428628132558302028340916917451310123821747223821 [7093385725843667,7372828609060517,7693220362358895,8064273423524734,8499035436522465,9015455314113006,9638923181586112,10406572461059239]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3355 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab305 FermatRank64Midwindow.lab305) : False:=by
  exact _c.finish FermatRank64Midwindow.lab305 FermatRank64Midwindow.lab305 h 3000000000000001 38 457217147566678771751532067559499693501105649333898342301225578207584318372653629178989279702925455654912 228608573783340765746896654512165999459301096029848800456843915547189594669514697364876786658091715504371 [6295606604842194,6488243525717685,6704798813231520,6950021986641444,7230009195319192,7552716891276167,7928730049863481,8372445350848043,8903956692359354]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3353 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab305 FermatRank64Midwindow.lab659) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3354 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3355 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3357 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab161 FermatRank64Midwindow.lab835) : False:=by
  exact _c.finish lab161 FermatRank64Midwindow.lab835 h 2887385612654527 38 4357020253050420868819538751950982983672066845093585701478716638900027485339845361656811923956074953937349318077841408 2178510126525224018964242934062275014526787564972902510720837274398443448343305738544194089892573951477784418706595131 [6093934473088079,6282500692930305,6494630480559401,6735035011966625,7009771042907473,7326758244764082,7696555102856448,8133557843747745,8657918366945319]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3358 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 lab413) : False:=by
  exact _c.finish FermatRank60Midwindow.lab344 lab413 h 2887385612654527 39 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682351553375257850687974738594400269085989703766299146665500255990258103747997124730047786181 [5527573536939547,5663862007990045,5814986975224356,5983510569916393,6172620900001373,6386335658705676,6629790735055341,6909658323021239,7234767798484326,7617054176518577]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3356 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank64Midwindow.lab835) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3357 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3358 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3352 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank64Midwindow.lab865) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n3353 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3356 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3348 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank64Midwindow.lab872) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3349 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3352 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3344 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank60Midwindow.lab1492) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3345 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3348 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3340 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab344 FermatRank60Midwindow.lab1494) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3341 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3344 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3360 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab390 FermatRank60Midwindow.lab656) : False:=by
  exact _c.finish FermatRank60Midwindow.lab390 FermatRank60Midwindow.lab656 h 1219767446077951 39 57152143445834846468941508444937461687638206166737292787653197275948039796581703647373659962865681956864 28576071722917646247535960797412828144109822956616643572584904783675232707022592518646638151898406251899 [4997316171415642,5440727088642356,6002077486977219,6735639861335251,7735019619928293,9176671724702076,11437608267705916,15493440529490895,24888368047630100,70466638964263255]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3362 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab43 lab364) : False:=by
  exact _c.finish lab43 lab364 h 1219767446077951 39 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729430801400227460290469917992737342955951815012008146951073586417191505633271850195578419323 [3715246852640883,3926652108739028,4177191105129124,4478838371478185,4849008781225840,5314043054585492,5915766786742398,6724829715371980,7870704339945924,9618997929820821]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3363 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 lab448) : False:=by
  exact _c.finish FermatRank60Midwindow.lab195 lab448 h 980756872896511 40 111625280167646184509651383681518479858668371419408774975885150929586015227698639936276679614972035072 55812640083823755456368771345628463569314396874686808603416665594718989979847564504733156155054385189 [3366255140159281,3590161881629875,3860455027078999,4193214945172510,4612925666799940,5158789647373698,5897743749182999,6954255671882269,8589047446789107,11455793411029770,17789018381609866]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1491) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3362 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3363 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3359 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1493) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3360 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3361 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3339 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1494) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163569995743∈X
  · exact n3340 _c _card _cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3359 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3331 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab195 FermatRank60Midwindow.lab1495) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3332 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3339 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab927 FermatRank60Midwindow.lab927) : False:=by
  exact _c.completeState row3369 (by simpa only [same3369] using h) (close3369)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab839 FermatRank62Midwindow.lab839) : False:=by
  exact _c.completeState row3370 (by simpa only [same3370] using h) (close3370)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab839 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n3369 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3370 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1441 FermatRank62Midwindow.lab1441) : False:=by
  exact _c.completeState row3372 (by simpa only [same3372] using h) (close3372)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356) : False:=by
  exact _c.finish FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab356 h 3000000000000001 38 7144017930729355808617688555617182710954775770842161598456649659493504974572712955921707495358210244608 3572008965364687479897546755464812889660753893255773137172341683119445509974638972042034164048720547117 [14175247590650665,15762147609542756,17874320966956067,20824294714520482,25233861167867113,32542372113851355,47008414568779068,89235376165443249,2133329705127195015]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3371 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank62Midwindow.lab1441) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n3372 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3373 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3367 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab356 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3368 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3371 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3374 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925) : False:=by
  exact _c.finish FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab925 h 1219767446077951 39 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647022573582263129176645118122810676914605358503285149173478832997379015446007076118616973 [5194574979464725,5681814515702785,6305196123359995,7131046340285437,8277129456847952,9974504302590502,12746912083395987,18088969512624519,32658892812475345,231880340789001819]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3366 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab327 FermatRank60Midwindow.lab927) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163569995743∈X
  · exact n3367 _c _card _cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3374 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3379 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1464 FermatRank62Midwindow.lab1464) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1464 FermatRank62Midwindow.lab1464 h 3000000000000001 36 1197648607671116919719412804187784199035137861657782313422355635464106205634288337536851173696907575531879792260622747496613937152 598824303835559888706897534190385296611987206901975352446017948018826288340026674381151219084318643094502149650498181641415969449 [15087460067020669,17050263701540068,19774100193493583,23808020632946104,30396459835239683,43090216741013229,77702591625518464]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab414 FermatRank64Midwindow.lab414) : False:=by
  exact _c.finish FermatRank64Midwindow.lab414 FermatRank64Midwindow.lab414 h 3000000000000001 37 36549334950900784903546533330926031464695369313286813764109974226809881763741709519557225759793322007198479988422325057880064 18274667475450449748232940890890971631448897931415210739380657274661813623727497111684757175330161010500175834056912599988947 [11801125242923789,12848144995161374,14177918280451201,15922864101173196,18313382869394831,21789050253725973,27305696538377137,37408307249799287]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab414 FermatRank62Midwindow.lab1464) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n3379 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3380 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab680 FermatRank64Midwindow.lab680) : False:=by
  exact _c.finish FermatRank64Midwindow.lab680 FermatRank64Midwindow.lab680 h 3000000000000001 37 981866347984645652005139434031656858854636251864968782186188619560132473286499639029735143329330713781872650878976 490933173992324399893044739361180300047164762038581911851046768637999330306709946892952963768526469278949540717399 [11541163585387421,12532276790629254,13783601606693691,15413098835811153,17622720806832541,20789355631319353,25706601637863549,34380700094193688]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab407 FermatRank62Midwindow.lab407) : False:=by
  exact _c.finish FermatRank62Midwindow.lab407 FermatRank62Midwindow.lab407 h 3000000000000001 38 29964182982929859985508405579579371913288459834746361761053119493412245888870228241874241434610922661800312832 14982091491464989248763533171027590661928623246539088754045735343551048097050418708642581683207803141937962797 [9607793084772803,10215944886344007,10947386930213476,11843840071012556,12968242660111669,14420203101796542,16367259659403035,19114690035958528,23283682562521747]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab407 FermatRank64Midwindow.lab680) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n3382 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3383 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n3381
