import BinaryChildSieveClash01
import BinaryChildSieveSets10
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets17
import BinaryChildSieveSets21
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank62Sets00
import FermatRank62Sets13
import FermatRank62Sets16
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank70Sets00
import FermatRank70Sets02
import FermatRank70Tree224
import FermatRank70Tree225

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7276 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab15 FermatRank64Midwindow.lab477) : False:=by
  exact _c.finish lab15 FermatRank64Midwindow.lab477 h 1219767446077951 39 160750580670104224071723558528270883843743500103015264079293953063120035058206576532195342298166357125335037601333112053031417327631990784 80375290335053235005593079699393910754530293282596989362696893224457143645888864796805887565557107833665860805728399001078027733148213409 [2791380956846509,2889349160643223,3000343251890258,3127146128100602,3273394200356192,3443931781316995,3645358039173249,3886900748890114,4181869833606703,4550195358214621]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7277 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab23 lab165) : False:=by
  exact _c.finish FermatRank64Midwindow.lab23 lab165 h 1219767446077951 40 1255863911485189250560340301002116280029246094554806750619484008305625273892238879157776111704424665041679981260414937914307947872124928 627931955742604428074103602580446781783723025188727282514648849760834428067178014195971720341551760856633417476756074398665844632476127 [2562257087134245,2636665904324460,2719807086158069,2813313656415696,2919252893730981,3040280957875494,3179868651774484,3342639670101672,3534892644046652,3765435100487140,4046970806715976]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7275 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab23 FermatRank64Midwindow.lab477) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7276 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7277 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7279 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab7 FermatRank66Midwindow.lab206) : False:=by
  exact _c.finish FermatRank66Midwindow.lab7 FermatRank66Midwindow.lab206 h 609883723038847 40 5267475027397975214382237565854380321791787011375604173350304253972317308787313099806976976426315190282978512120483415753733482991845074010112 2633737513699032079506773679001763110490420359790338023469352718186450174755613115369962528215404060729249733335529159724832030488257609482207 [2368878233494078,2558052607712443,2792820668793175,3091923988436503,3486006816441563,4028848687660076,4824276740386679,6102035180153671,8491724020018831,14562754720137309,61342001044540799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7280 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatRank66Midwindow.lab250) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s510 FermatRank66Midwindow.lab250 h 609883723038847 41 9811436808478041020002658601579033437728485113709427739214718814887697452283116243420125872690817695638124853596991702455530842750976 4905718404239120774790480548956400507427235294587186665742492647118203865762440562395160929135273717244051413853650526827933233463263 [2006032788543495,2127807494647453,2272854921106017,2448551511266143,2665759321519425,2941160653013947,3301759389262146,3794324317654467,4507522196642405,5632376293270384,7669884651230346,12488942266094068]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7278 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatRank64Midwindow.lab625) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7279 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7280 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7274 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatRank64Midwindow.lab629) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n7275 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7262 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatRank62Midwindow.lab1329) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n7263 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7274 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7236 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatWindowSuccessorSieve.s859) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n7237 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7262 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7220 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s510 FermatWindowSuccessorSieve.s863) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n7221 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7236 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7283 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab8 FermatWindowSuccessorSieve.s687) : False:=by
  exact _c.finish FermatRank66Midwindow.lab8 FermatWindowSuccessorSieve.s687 h 609883723038847 40 149708360292324046263983072181806207756358776167804869603654711306402451321896276048951369038723434024110423937577119832392859648 74854180146163368935858329635967940902798736013720049063634833317719408895257708453053226007240288650024172471133653057164265259 [2224816914057699,2386875753116546,2585087845595650,2833070058240716,3152259308540238,3578467396541392,4176356917597522,5075822142984674,6581987986467156,9621065896311172,18958071904083879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7284 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s531 FermatRank66Midwindow.lab198) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s531 FermatRank66Midwindow.lab198 h 609883723038847 41 278853551097817805156080186705675363086832270338767896599424465198819434869841255338771956113583285406437560799675285504 139426775548911904677441870664155245141019440447202224937984432325484782570855076546856043859000121773639573907497273131 [1904166728830194,2010851443998966,2136703631099135,2287398701180975,2471098050409947,2699977608299207,2993042348050657,3381694788090923,3921814012528661,4723375046537133,6036813040349703,8582455682053058]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7282 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s531 FermatWindowSuccessorSieve.s687) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7283 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7284 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7288 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab12 FermatRank62Midwindow.lab1074) : False:=by
  exact _c.finish FermatRank66Midwindow.lab12 FermatRank62Midwindow.lab1074 h 609883723038847 39 31014120888061222537160785046168620887827042519497077642859330464697339177193116518561923365302336110650030596053881116385836778955399093026816 15507060444030842066830932948413341024354599009903846536412599753384340909419636912568150852165621456419832146210724372160530612845143859290639 [2620363698169686,2869272910471072,3188523658038385,3612840144965396,4204303752942563,5085902332533800,6540495537663529,9395647160917840,17552048213214140,237118853350299468]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7289 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab13 FermatRank66Midwindow.lab201) : False:=by
  exact _c.finish FermatRank64Midwindow.lab13 FermatRank66Midwindow.lab201 h 609883723038847 40 57768301829809737460987242024705970450913612767117242594918851674901953297095590305629974911552548614610043533246742778245055636307968 28884150914905401243049224042268721888131860977258914286031564761756614264519801194626296746079621347353835803717260129563611779457551 [2169650319864950,2321913164618058,2507119401327548,2737257297454696,3030934899291439,3418681021875681,3954311550990925,4742365322907151,6016285978009026,8425654760229846,14708892807857929]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7287 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab13 FermatRank62Midwindow.lab1074) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7288 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7289 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7290 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab42 FermatRank64Midwindow.lab486) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7286 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab42 FermatRank62Midwindow.lab1074) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n7287 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7290 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7293 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab3 FermatRank66Midwindow.lab204) : False:=by
  exact _c.finish FermatRank66Midwindow.lab3 FermatRank66Midwindow.lab204 h 609883723038847 40 220368583029974889606427162264655954173712206905812235240626723003013432682402001593131923338136858423652814991938563454609129472 110184291514990008047500621843765069628541663010027098685498642692249998142105051697193375523143103830096646493849338082684425841 [1719450495952514,1803585867445658,1901527644177579,2016977978277312,2155092574094873,2323271704731776,2532530878249926,2800015652479278,3153954910288773,3644342810067272,4368924846513512]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7294 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab9 FermatRank66Midwindow.lab253) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7292 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab9 FermatRank62Midwindow.lab1327) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n7293 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7294 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7295 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s433 FermatRank64Midwindow.lab627) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7291 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s433 FermatRank62Midwindow.lab1327) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n7292 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7295 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7285 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s433 FermatWindowSuccessorSieve.s857) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n7286 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7291 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7281 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s433 FermatWindowSuccessorSieve.s861) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n7282 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7285 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7219 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s433 FermatWindowSuccessorSieve.s863) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n7220 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7281 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7299 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab9 FermatWindowSuccessorSieve.s688) : False:=by
  exact _c.finish FermatRank66Midwindow.lab9 FermatWindowSuccessorSieve.s688 h 609883723038847 40 80375290335052112035861779264135441921871750051507632039646976531560017529103288266097671149083178562667518800666556026515708663815995392 40187645167526778564985987389407518819504406589858545242639250996238697023400263361899944535077589209157263630295718431564885762701610877 [2224776636150821,2386828205083141,2585030605073004,2832999451157244,3152169467414461,3578348311332057,4176189945029911,5075568032080407,6581547349114660,9620094073684216,18954173167012135]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7300 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s534 FermatRank66Midwindow.lab199) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s534 FermatRank66Midwindow.lab199 h 609883723038847 41 149710644660614639587442910790695700648933183497763484790263653791621360050706729788515104258587916498384473474075190772331708416 74855322330308931582523538617043787519296931807581304754759125351305187418550577087408348881550395056872858287118805458316775293 [1904137943864558,2010818540728366,2136665527814365,2287353884692323,2471044333010033,2699911697980082,2992959039077272,3381585311306769,3921662311180392,4723148122651998,6036430416159825,8581656570080530]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7298 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s534 FermatWindowSuccessorSieve.s688) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7299 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7300 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7304 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab13 FermatRank62Midwindow.lab1075) : False:=by
  exact _c.finish FermatRank66Midwindow.lab13 FermatRank62Midwindow.lab1075 h 609883723038847 39 16650833433729993452895488979523607815172267094837493575516749337926611088635537631453124784880182900192633283981993629487747768175820721026649622052864 8325416716865120639915592586620289340991153635122117686627329063933038139914811426828982762486969314361079887056882134356974510391784772261300950769017 [2620306392810928,2869202393177151,3188434222201816,3612722132740788,4204139372805475,5085654714562077,6540073622102532,9394749301983620,17548814063844290,236510380464545949]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7305 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab14 FermatRank66Midwindow.lab202) : False:=by
  exact _c.finish FermatRank64Midwindow.lab14 FermatRank66Midwindow.lab202 h 609883723038847 40 31014594125989812338530065453655287279136976403812865867310668039930259973994526325637707086056811549128281481530505473702676162451171727900672 15507297062995192069176323029158106282773027648462953891758378042332309666169211274420392049810257903505803196864060077694652384780975388466553 [2169612014639501,2321868169528884,2507065561544094,2737191385338592,3030851840614908,3418572333899387,3954161861055369,4742143502268843,6015917826503251,8424909421998074,14706545794290719]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7303 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab14 FermatRank62Midwindow.lab1075) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7304 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7305 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n7303
