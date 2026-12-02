import BinaryChildSieveClash01
import BinaryChildSieveSets12
import BinaryChildSieveSets31
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets18
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank66Sets05
import FermatRank68Sets00
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Sets06
import FermatRank70Tree197
import FermatRank70Tree199
import FermatRank70Tree202
import FermatRank70Tree203

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6587 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab303 FermatRank66Midwindow.lab445) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n6588 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6589 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6583 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab303 FermatRank62Midwindow.lab1955) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6584 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6587 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6592 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab70 FermatRank68Midwindow.lab407) : False:=by
  exact _c.finish lab70 FermatRank68Midwindow.lab407 h 1219767446077951 41 3103791170105112171481272823983713941727787394254028261501669763636072846842887013491151416847901014371682315845767501185024 1551895585052573203740622035663585253880090282772383998790552830750451867407864811690431668587881600071477857523107349338923 [3717006603609791,3917515589174716,4153034219131472,4433608782956854,4773535943809474,5193876413903703,5726991844354859,6425299135295222,7379654567394244,8762500485744862,10945951947422929,14908544966090493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6593 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab43 lab354) : False:=by
  exact _c.finish FermatRank68Midwindow.lab43 lab354 h 1219767446077951 42 6062092129111547209924360984343191292437084754402398948245448757101704778990013698224905111031056668694692023136264650752 3031046064555810696357057199992357871896412437414747661996682108913562960003156748627953914784420990021915817179159705771 [3432168974353853,3591031808675811,3774474067970974,3988678483334050,4242091177529783,4546561741635630,4919249621909045,5385973556797186,5987462429340507,6791934506228286,7922997006002029,9630178514460383,12504069659335112]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6591 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab43 FermatRank68Midwindow.lab407) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6592 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6593 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6595 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab58 lab284) : False:=by
  exact _c.finish lab58 lab284 h 980794302729343 42 24248368516446188839697443937372765169748339017609595792981795028406819115960054792899620444124226674778768092545058603008 12124184258223244950546677440207245875391872006694969293502690796390966340235614026790451899993824581224130218146650287989 [3382803280404687,3597704207569700,3854836617980918,4168005732394924,4557769731858902,5056144154981286,5715875678382608,6630463360209510,7982937187013532,10186750249760114,14414931038848673,25826044852420440,165968787966873773]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6596 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 lab495) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s513 lab495 h 980794302729343 43 47360094758683962577534070190181181972164724643768741783167568414857068585859482017382071179930130224177281430752067584 23680047379342303870608001145654662125424572459479613954598451599670119335783667879185626034058224398347855343171019253 [3156538614394236,3332557079076675,3539562291223438,3786526479220136,4086255793859282,4457683080932245,4930029536739579,5550891906368929,6403381018390602,7646840663083523,9630259568034874,13293910603338352,22341773038942948,81532024420783153]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6594 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank68Midwindow.lab472) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6595 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6596 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6590 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank62Midwindow.lab1960) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6591 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6594 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6582 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank62Midwindow.lab1965) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6583 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6590 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6570 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank60Midwindow.lab1473) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6571 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6582 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6550 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank60Midwindow.lab1478) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6551 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6570 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6534 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank60Midwindow.lab1483) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6535 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6550 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6442 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank60Midwindow.lab1488) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n6443 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6534 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatRank60Midwindow.lab1490) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n6391 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6442 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6358 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatWindowSuccessorSieve.s1252) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n6359 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6390 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6344 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s513 FermatWindowSuccessorSieve.s1254) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n6345 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6358 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6601 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab932 FermatRank62Midwindow.lab932) : False:=by
  exact _c.finish FermatRank62Midwindow.lab932 FermatRank62Midwindow.lab932 h 3000000000000001 40 28206748227015450794995067592208844689705595442997875444976170004682278796817963742315931415378817395784387339424993040631121051648 14103374113507793120744679091255958298843333308304479972631402978289136242599686999382085408077080145633224204446256681040959115769 [8330004663391323,8727595471630495,9189284084895155,9731929836731156,10378872833978349,11163379067672141,12134544632886221,13367983434214677,14986525614502083,17203889756864758,20427830308852289]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6602 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab376 FermatRank62Midwindow.lab376) : False:=by
  exact _c.finish FermatRank62Midwindow.lab376 FermatRank62Midwindow.lab376 h 3000000000000001 41 23124693414069713329586191709809692587534845790936413584103059176883686997383209859411115518833089204169751526375424 11562346707034921665375057002888981208645188202628404059775437106907000651892442284089632639359690856811485148019719 [7293107241282604,7563705567471272,7870710751012746,8222000086230558,8627900038907715,9102218324682012,9663845921532273,10339333419984484,11167211048862636,12205604233826739,13546504910822692,15344642052632775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6600 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab376 FermatRank62Midwindow.lab932) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6601 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6602 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6604 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab763 FermatRank62Midwindow.lab763) : False:=by
  exact _c.finish FermatRank62Midwindow.lab763 FermatRank62Midwindow.lab763 h 3000000000000001 41 52539162760629227003073445693047427925664177989583230474919397392649722838435254511080554528867485738889104387583198101504 26269581380314832974393624354292033290026096398560178401829519168490999135156727361276025876738648799664054253609233289721 [4907453485586393,4986719616538122,5072859353195665,5166807290192462,5269675500015727,5382797761126544,5507787706028300,5646616283442778,5801716457673033,5976127014009433,6173693642233844,6399355807116484]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6605 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab95 FermatRank62Midwindow.lab95) : False:=by
  exact _c.finish FermatRank62Midwindow.lab95 FermatRank62Midwindow.lab95 h 3000000000000001 42 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007585202796684041206234746155013298904708378927263645239743404928576433907950486716940960571915271 [4577922649165772,4637414365926438,4701567821706770,4770953296997684,4846238044746626,4928207817403454,5017794394982418,5116111160931313,5224499611301472,5344590928917039,5478388640496092,5628381288339105,5797698651117160]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6603 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab95 FermatRank62Midwindow.lab763) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6604 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6605 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6599 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab95 FermatRank62Midwindow.lab932) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6600 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6603 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6609 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab972 FermatRank62Midwindow.lab972) : False:=by
  exact _c.finish FermatRank62Midwindow.lab972 FermatRank62Midwindow.lab972 h 3000000000000001 40 451307971632247212719921081475341515035289527087966007119618720074916460749087419877054902646061078332550197430799888650097936826368 225653985816125020058340822399982390750611451869184147557206658851166422711270419326722053147279635418581362394578901289333013537689 [6384784448042338,6574997695439232,6787862545954544,7027681384711763,7299919821517448,7611628311524568,7972061492710841,8393612582681375,8893267140495137,9494947369912740,10233455777551952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6610 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab424 FermatRank62Midwindow.lab424) : False:=by
  exact _c.finish FermatRank62Midwindow.lab424 FermatRank62Midwindow.lab424 h 3000000000000001 41 369995094625115413273379067356955081400557532654982617345648946830138991958131357750577848301329427266716024422006784 184997547312559017293022209778644983181618946719450134465614194969618274760214993629932089677061933243432951592577639 [5787100135035444,5924706384743474,6076606292620389,6245148964574434,6433228095131060,6644449490190323,6883364482367051,7155801597734781,7469348364051578,7834069026417035,8263604902840349,8776918588557712]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6608 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab424 FermatRank62Midwindow.lab972) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6609 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6610 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6611 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab223 FermatRank62Midwindow.lab849) : False:=by
  exact _c.finish FermatRank62Midwindow.lab223 FermatRank62Midwindow.lab849 h 1219767446077951 42 689169568242720166730469218188813107834304743735087322715015982892623156231141384226415023768934285764984832 344584784121363748866306033330358693602036283931435768741821003105270464038760205440734866525833099798440551 [3948317201684500,4176167106116985,4445537850345994,4768916645935787,5164355907194256,5658962315964137,6295387143429766,7144833824174139,8335752404243103,10125844108963773,13119275106764464,19143711054348511,37523342056182273]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6607 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab223 FermatRank62Midwindow.lab972) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6608 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6611 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6614 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab60 FermatRank68Midwindow.lab395) : False:=by
  exact _c.finish FermatRank68Midwindow.lab60 FermatRank68Midwindow.lab395 h 1219767446077951 41 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139878877230286450656520051356629581895031277377699136227787364994974793060259666549247652355660452307303 [4193164838986464,4465287929560667,4792237719044836,5192439915992394,5693618319618317,6339506630543361,7203355124393805,8417886600762230,10251025468038453,13336880254739704,19626050069136236,39489016673665403]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6616 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab114 FermatRank68Midwindow.lab315) : False:=by
  exact _c.finish lab114 FermatRank68Midwindow.lab315 h 1219767446077951 41 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139895794108206500701571853248675175452597457806054784410029763962503946298951048443568944197229901443039 [4041960457766536,4290112809017927,4586111793291141,4945271887773585,5390223847753796,5955876359115954,6699049075929552,7718863171354884,9205109988265203,11572663878719785,15935775726833674,26655291459095644]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6617 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab309 lab184) : False:=by
  exact _c.finish FermatRank62Midwindow.lab309 lab184 h 1219767446077951 42 722646669189678541549568490931552893360463930966762924503220599277615218668225308106597359963534037630304735199232 361323334594843304290158640080911862944910847700694033516690229472091528261484713635110698199891216620251826086329 [3762370697610419,3963901071184527,4200128776785599,4480858573521374,4819973537109427,5237801640080243,5765346642983854,6452355672189735,7384005273264103,8719274202514532,10792979494104656,14451797571051952,22637520614309150]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6617
