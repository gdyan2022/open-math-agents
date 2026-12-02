import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets14
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets00
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Sets00
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree107
import FermatRank70Tree108

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3539 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank66Midwindow.lab278) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3540 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3541 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3537 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank66Midwindow.lab389) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3538 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3539 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3529 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank62Midwindow.lab1680) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3530 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3537 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3497 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank62Midwindow.lab1691) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3498 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3529 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3481 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank62Midwindow.lab1694) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3482 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3497 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3465 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab75 FermatRank60Midwindow.lab1121) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3466 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3481 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3546 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1036 FermatRank62Midwindow.lab1036) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1036 FermatRank62Midwindow.lab1036 h 3000000000000001 39 225647099560596526772960651211285824395476238362041588405174145001188082084808490007481263773274035887022697226102663083455472992256 112823549780298932859790784299674507801278420039716588646886660895423687751208797991541416179005411943643649672177733591342753682319 [6572507630538532,6785138861747806,7024683011833858,7296594877074558,7607910190897940,7967863108725136,8388817630251916,8887716410298759,9488416467772442,10225617165671068]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3547 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab136 FermatRank64Midwindow.lab136) : False:=by
  exact _c.finish FermatRank64Midwindow.lab136 FermatRank64Midwindow.lab136 h 3000000000000001 40 184991901764671327395468949003377672437705754314890569267430502769503605470808855275697177350987353304195766396387328 92495950882336288381778790548265270968094514880570647003011833446563315088026821316818974549463468841042034837638769 [5922734971315501,6074479358088309,6242843331405730,6430715427256601,6641694728824249,6880323666233063,7152418762252448,7465551026420754,7829761434880766,8258657629763738,8771151906366289]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3545 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab136 FermatRank62Midwindow.lab1036) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3546 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3547 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3549 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab408 FermatRank64Midwindow.lab408) : False:=by
  exact _c.finish FermatRank64Midwindow.lab408 FermatRank64Midwindow.lab408 h 3000000000000001 40 28205887445074565846620081401410728049434529795255198550646768125148510260601061250935157971659254485877837153262832885431934124032 14102943722537391659047693462292726029277494853958396864306443684050109668913528553703357548921357931010806522714144241421193585879 [5187970037072431,5286837054736076,5395061856186249,5514039013987364,5645454693156752,5791367066351738,5954314894782959,6137466497716650,6344827796091852,6581538694661281,6854304897036183]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3550 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab385 FermatRank62Midwindow.lab385) : False:=by
  exact _c.finish FermatRank62Midwindow.lab385 FermatRank62Midwindow.lab385 h 3000000000000001 41 23123987720583915924433618625422209054713219289361321158428812846187950683851106909462147168873419163024470799548416 11561993860292056585714181586200259898108150030625566032091948604342823380495761425961463518191184689400446160940329 [4806580185273819,4880048509781706,4959745624050008,5046498727541885,5141288276329581,5245285199512176,5359899514276727,5486844631741014,5628223597806084,5786646524341894,5965393215417992,6168642672407950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3548 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab385 FermatRank64Midwindow.lab408) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3549 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3550 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3544 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab385 FermatRank62Midwindow.lab1036) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3545 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3548 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3552 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab20 FermatRank62Midwindow.lab1010) : False:=by
  exact _c.finish FermatRank66Midwindow.lab20 FermatRank62Midwindow.lab1010 h 1219767446077951 41 344574268468974767989421168348524109344381381412764208889436913224875192103551431141229676736495184347398144 172287134234489159647441472901761105707739922817130463484261454819114761335001474290150114429328434142596721 [3978127243427032,4216505451505400,4499982536756992,4842694071054887,5265372280106710,5799702364380608,6496656372618352,7443802128304341,8805330468413675,10929329555291758,14705372699283284,23287502049068640]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3553 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab106 FermatRank66Midwindow.lab157) : False:=by
  exact _c.finish FermatRank62Midwindow.lab106 FermatRank66Midwindow.lab157 h 1219767446077951 42 43071783558621845998677646043565513668047672676595526111179614153109399012943928892653709592061898043424768 21535891779311183210921046362564038809793361069117468723344647716937030058086833379087207635600164197182761 [3476046096805663,3640281510478273,3830303457264972,4052702420742714,4316523880474109,4634528825839933,5025319801677602,5517115461025381,6154886213129298,7014951237508341,8238060232775014,10115574801440224,13364500781391601]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3551 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab106 FermatRank62Midwindow.lab1010) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3552 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3553 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3543 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab106 FermatRank62Midwindow.lab1036) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3544 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3551 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3557 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab26 FermatRank62Midwindow.lab1045) : False:=by
  exact _c.finish FermatRank66Midwindow.lab26 FermatRank62Midwindow.lab1045 h 1219767446077951 40 2959870428234741238327503184054042759003292069038249108278888044312057687532941684411154837615797652867132262342197248 1479935214117382779218556610027364273612698831318117958377544132548166326911896789686369392048210998865729958120700689 [4868186000302132,5272561328208648,5777748756578520,6426815919698797,7291435620611877,8500363664314827,10310396013627338,13318190489132501,19300528563882567,36985898570357337,1636762030374498082]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3558 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab433 FermatRank66Midwindow.lab183) : False:=by
  exact _c.finish FermatRank62Midwindow.lab433 FermatRank66Midwindow.lab183 h 1219767446077951 41 369983803529342654790937898006755344875411508629781138534861005539007210941617710551394354701974706608391532792774656 184991901764673176010188900536574896149323841997218462527215123426681424692599408853099906769868965476115513663823049 [4102892771810479,4360566035947715,4668817645827659,5044160149990967,5511171745287358,6108105933870245,6897939463808845,7992194733591803,9608882962474122,12239463011591577,17273415041010458,30774376350624277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3556 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab433 FermatRank62Midwindow.lab1045) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3557 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3558 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3560 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab22 FermatRank62Midwindow.lab1023) : False:=by
  exact _c.finish FermatRank66Midwindow.lab22 FermatRank62Midwindow.lab1023 h 1219767446077951 41 5513188295503596287830738693576385749510102102604227342230990611598003073656822898259674827783922949558370304 2756594147751830587190881359646246412187229303851429339698503325251641059957379695008496498764708523320458001 [3483629759146135,3653133187319753,3850073567555250,4081699221928265,4358058174045183,4693494379538303,5109218339571251,5637974505555114,6333114771098744,7287836728578410,8680921815955853,10904249736110342]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3561 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab232 FermatRank66Midwindow.lab167) : False:=by
  exact _c.finish FermatRank62Midwindow.lab232 FermatRank66Midwindow.lab167 h 1219767446077951 42 689148536937949535978842336697048218688762762825528417778873826449750384207102862282459353472990368694796288 344574268468979435478713965954178669364647675169248115539742189976670664117495630824748023762782632578391241 [3100621847816349,3221790877506369,3359646905894266,3517891966438704,3701410608422700,3916783027320911,4173090783672691,4483230191069400,4866150346655037,5350876214881760,5984232478451197,6846958976765565,8091206176375878]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3559 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab232 FermatRank62Midwindow.lab1023) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3560 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3561 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3555 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab232 FermatRank62Midwindow.lab1045) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3556 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3559 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3565 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab67 FermatRank68Midwindow.lab402) : False:=by
  exact _c.finish FermatRank68Midwindow.lab67 FermatRank68Midwindow.lab402 h 1219767446077951 40 739967607058685309581875796013510689750823017259562277069722011078014421883235421102788709403949413216783065585549312 369983803529346691206029035303547336708743400680490289466059977008416883537901652549574878604255716001402280660827153 [3666459421794505,3865259382978020,4099222443021316,4378583021618211,4717973983976035,5139073976461218,5675428479022020,6381857017543904,7354495390094809,8778756354169621,11064298928931905]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3566 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab24 FermatRank68Midwindow.lab296) : False:=by
  exact _c.finish FermatRank66Midwindow.lab24 FermatRank68Midwindow.lab296 h 980756872896511 41 5780996930145978981108404656355552263678304822340330289607203211546987670962776727365536792218354790756117699887104 2890498465073025029419273382867521518131759227082496275656751495435974671352862825341207333904085907920419227324879 [3334671403576056,3547532200843714,3802717689272878,4114245035925825,4503089139930099,5002111273556616,5665868799095131,6592060481618653,7974676337663376,10261415040884949,14769939633244481,27797418558198084]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3564 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab24 FermatRank62Midwindow.lab1690) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3565 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3566 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3568 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab35 lab365) : False:=by
  exact _c.finish lab35 lab365 h 1219767446077951 41 92495950882335663697734474501688836218852877157445284633715251384751802735404427637848588675493676652097883198193664 46247975441168418552720960483953250596571325095559739131358118002320762781591997863307094118061086128774910294332873 [3231897968719304,3370914636424644,3530566071043880,3715814929612101,3933353918614661,4192431670233056,4506201654811643,4894026185642606,5385630033751696,6029103532651066,6907677773319922,8178996589532653]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3569 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab324 lab263) : False:=by
  exact _c.finish FermatRank62Midwindow.lab324 lab263 h 980756872896511 42 722624616268247372638550582044444032959788102792541286200900401443373458870347090920692099027294348844514712485888 361312308134128770489653946851593653108991406926397636450689264562270202094752462889016985415311473326817334722839 [2984777419211009,3141333901379121,3324423979068269,3541417670164088,3802692971818063,4123344818539927,4526208518405410,5047550682604973,5748646690937590,6741828110324642,8257650871844194,10855963224905976,16340290013564989]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3567 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab324 FermatRank66Midwindow.lab390) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3568 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3569 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3563 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab324 FermatRank62Midwindow.lab1690) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3564 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3567 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3572 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab40 lab371) : False:=by
  exact _c.finish lab40 lab371 h 1219767446077951 41 1378297073875899071957684673394096437377525525651056835557747652899500768414205724564918706945980737389592576 689148536937959502739935892093025671461213196991996345045179041598651445185967608147391910106175189168552977 [2834932005416117,2931992523539731,3041464238686295,3165890290162958,3308559562253619,3473801659633450,3667433921531674,3897460492625407,4175206464244999,4517239540823547,4948800710693777,5510334547699755]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3572
