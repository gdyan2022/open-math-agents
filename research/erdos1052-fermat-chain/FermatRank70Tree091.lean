import BinaryChildSieveClash01
import BinaryChildSieveSets12
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets17
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Tree086
import FermatRank70Tree087
import FermatRank70Tree089
import FermatRank70Tree090

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2966 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab101 FermatRank68Midwindow.lab406) : False:=by
  exact _c.finish FermatRank68Midwindow.lab101 FermatRank68Midwindow.lab406 h 1219767446077951 41 11839662369093032015153172373861682147021408223178694568437102402348591593496484324417349523487947435055740178046910464 5919831184546578019502907368087957705983416459179327381415252384714345931883654374267771681870402368120355781444354497 [3913974181503650,4142734665191085,4413946984005742,4740636618516918,5141764957882734,5646045419974000,6299137957932283,7178315256567476,8425548348447030,10333145045133016,13614391662599034,20587797937871199]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2967 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab42 FermatRank68Midwindow.lab377) : False:=by
  exact _c.finish FermatRank68Midwindow.lab42 FermatRank68Midwindow.lab377 h 1219767446077951 42 23124340564634828154596039792698597943401187935895887828978715629587092956047820946127635788062397334093242535247872 11562170282317549147319864965177990762256963373888921996108732004028973370974408345801612985594450735732057340885569 [3595254855399032,3774545011969231,3983108459180972,4228751822642920,4522328393669726,4879385082032923,5323007239317414,5889018012965947,6636169557603214,7667982671204903,9185423195678898,11636845045647649,16267887563105700]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2965 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab42 FermatRank68Midwindow.lab406) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2966 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2967 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2969 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab84 FermatRank68Midwindow.lab268) : False:=by
  exact _c.finish FermatRank68Midwindow.lab84 FermatRank68Midwindow.lab268 h 1219767446077951 42 92497362258539312618384159170794391773604751743583551315914862518348371824191283784510543152249589336372970140991488 46248681129270204848298838450789758745292969329648811775164839652606081945872446135868804304648270031819363001751071 [3541123291840769,3713494035392433,3913516597657949,4148425112900350,4428218204815100,4767119017845374,5186069847948474,5717231237080340,6412655123884501,7362476331350027,8737537318798902,10905774631230659,14831643284359278]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2970 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank68Midwindow.lab454) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s512 FermatRank68Midwindow.lab454 h 1219767446077951 43 180658910661209594957781560880457796432821780749186623663896215856149163719123601141622154594237479172603457306624 90329455330605977851976239254671624294030432309846931707312257744723082107699945387618619620860611385776434302367 [3290626181726492,3429245155479776,3587753192964537,3770761639491219,3984426781164887,4237155992771243,4540740165510570,4912246220035017,5377339871388683,5976481426114350,6777380786824917,7902582395094252,9599066066342962,12449928252170445]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2968 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank68Midwindow.lab462) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2969 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2970 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2964 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank62Midwindow.lab1896) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2965 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2968 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2956 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank62Midwindow.lab1899) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2957 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2964 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2944 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank62Midwindow.lab1902) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n2945 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2956 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2928 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank62Midwindow.lab1906) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n2929 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2944 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2912 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank60Midwindow.lab1396) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n2913 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2928 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2840 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatRank60Midwindow.lab1399) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n2841 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2912 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2820 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatWindowSuccessorSieve.s1217) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n2821 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2840 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2818 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s512 FermatWindowSuccessorSieve.s1219) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n2819 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2820 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2975 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab931 FermatRank62Midwindow.lab931) : False:=by
  exact _c.finish FermatRank62Midwindow.lab931 FermatRank62Midwindow.lab931 h 3000000000000001 40 107596921711252463709335637670176422307718390637417597010218689442247429888157124522915489088665979331504200566340762654998528 53798460855626460327213290488648751318854907805552229844620816870909330887263167771961167403218762220273883313678543690424491 [9418805352663469,9965530122694947,10614061388723793,11395754877054815,12356315990375410,13565069062572489,15132477601249243,17245976875532700,20251159720060886,24863190604707372,32841090950440914]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2976 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab375 FermatRank62Midwindow.lab375) : False:=by
  exact _c.finish FermatRank62Midwindow.lab375 FermatRank62Midwindow.lab375 h 3000000000000001 41 88211012728057540605291819097222171992161633641667637475695849785568049178509166372154797244542767192933924864 44105506364028993769875431152712688140612830433173668335074173024389736029927596099078283943396461909348403541 [8092129502819855,8450731321856775,8863666937253291,9344297168469278,9910754575598686,10588282558356991,11413099961958044,12439093459090028,13750086952139063,15483984677664967,17884771983039061,21428803732181470]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2974 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab375 FermatRank62Midwindow.lab931) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2975 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2976 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2978 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab762 FermatRank62Midwindow.lab762) : False:=by
  exact _c.finish FermatRank62Midwindow.lab762 FermatRank62Midwindow.lab762 h 3000000000000001 41 200414884297647445852562110256732296771776658738809818420966508690728675365740665277308764101315251237720624667295744 100207442148824504498589083427442216868928100176390341085728782713535473751057463187710473648705980421175747841384619 [5256717882528975,5357470375882076,5467639592683364,5588610438168522,5722053385201770,5870002079950573,6034957710244039,6220031560665639,6429143113530321,6667300699785586,6941007827338438,7258866141578001]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2979 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab94 FermatRank62Midwindow.lab94) : False:=by
  exact _c.finish FermatRank62Midwindow.lab94 FermatRank62Midwindow.lab94 h 3000000000000001 42 164305814966666587824545463728200964615050020891553978390425163853108974506164279528250540130851356672 82152907483334002018738672450256160232659777206494063781322922720235944550771648544253141900159306069 [4872744820535979,4948082180496227,5029734989713553,5118532115619930,5215454107052673,5321669554538982,5438582436602976,5567894530029525,5711688788834212,5872542398780957,6053682606660057,6259205476499828,6494389358312426]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2977 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab94 FermatRank62Midwindow.lab762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2978 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2979 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2973 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab94 FermatRank62Midwindow.lab931) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2974 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2977 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2983 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab971 FermatRank62Midwindow.lab971) : False:=by
  exact _c.finish FermatRank62Midwindow.lab971 FermatRank62Midwindow.lab971 h 3000000000000001 40 1721550747380039419349370202722822756923494250198681552163499031075958878210513992366647825418655669304067209061452202479976448 860775373690024624529356161804545296923907237258074309007028942945968068892507865961375129713219113541496145051771176675839371 [7005500111801281,7253835486609859,7534999051129745,7855960993952131,8225815040043964,8656653818332494,9164916151084752,9773532390340939,10515479706955922,11439961403473839,12623786648827041]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2984 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab423 FermatRank62Midwindow.lab423) : False:=by
  exact _c.finish FermatRank62Midwindow.lab423 FermatRank62Midwindow.lab423 h 3000000000000001 41 1411376203648920649684669105555554751874586138266682199611133596569088786856146661954476755912684275086942797824 705688101824464932722952253501819104796134177383277085545227045558184273319425712622152219652376036495217122421 [6279071567882846,6455471167573491,6651928845649490,6872071985230569,7120458730942951,7402896985750416,7726904256812328,8102386668926935,8542669528729324,9066111839531657,9698731057790772,10478661445202462]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2982 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab423 FermatRank62Midwindow.lab971) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2983 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2984 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2985 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab222 FermatRank62Midwindow.lab848) : False:=by
  exact _c.finish FermatRank62Midwindow.lab222 FermatRank62Midwindow.lab848 h 1219767446077951 42 2628893039466665405192727419651215433840800334264863654246802621649743592098628472452008642093621706752 1314446519733345955303882266861753036747190103185712484996801761974182160463728994657440790295924431989 [4165696236146278,4426441276586012,4737825664238632,5116187975022952,5585742581141173,6183975421594846,6972180135607540,8057926126428555,9648891123745209,12204626920687942,16984559585408049,29128884121065884,122745899243866136]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2981 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab222 FermatRank62Midwindow.lab971) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2982 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2985 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2988 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab56 FermatRank62Midwindow.lab1616) : False:=by
  exact _c.finish FermatRank66Midwindow.lab56 FermatRank62Midwindow.lab1616 h 1219767446077951 41 352844050912230162421167276388888687968646534566670549902783399142272196714036665488619188978171068771735699456 176422025456116708301945244731420082453485085814589390496267407137816676450626152909829212997103958708409811317 [4445542035549163,4760264754489608,5143038744395010,5618611192284002,6225383703173303,7026336574675033,8132438964002574,9759111996008986,12386945039735418,17351069402002860,30260484499276663,146620458517476390]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2989 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab308 FermatRank66Midwindow.lab174) : False:=by
  exact _c.finish FermatRank62Midwindow.lab308 FermatRank66Midwindow.lab174 h 1219767446077951 42 2756594147751798143915369346788192874755051051302113671115495305799001536828411449129837413891961474779185152 1378297073875913693042393891444868690759085993556413772512429522014863962715609966778655510976119758323556331 [3959246407093985,4188695231334960,4460093163815097,4786101678401430,5185047724611214,5684491681676504,6327880270347123,7187920267990077,8396197608886459,10217908699613664,13279136281647146,19497261480024576,38954033577672615]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2987 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab308 FermatRank62Midwindow.lab1616) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2988 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2989 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2991 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab45 FermatRank62Midwindow.lab1578) : False:=by
  exact _c.finish FermatRank68Midwindow.lab45 FermatRank62Midwindow.lab1578 h 1219767446077951 42 657223259866666351298181854912803858460200083566215913561700655412435898024657118113002160523405426688 328611629933337373808182419827817868022534988477678532457809947724403468530709788380648655526698107253 [3287557273655847,3429351143576341,3592023044384797,3780550624324545,4001630470937610,4264490228633960,4582209186488468,4973962023771954,5469037888490669,6114522580510573,6991236605509896,8250538792599439,10212759115533256]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2992 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab62 FermatRank68Midwindow.lab163) : False:=by
  exact _c.finish FermatRank60Midwindow.lab62 FermatRank68Midwindow.lab163 h 1219767446077951 43 5134556717708330869517045741506280144220313152861061824700786370409655453317633735257829379089104896 2567278358854201789473372368516267789477866784074838215380073177126745041457688956629119933609779179 [3036551651903707,3148196543032180,3274461449789465,3418419335649486,3584069251829832,3776713627523451,4003536373131876,4274518631609080,4603947064867209,5013016041652445,5534576584570094,6222427675700402,7171180115779760,8564013299322695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2990 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab62 FermatRank62Midwindow.lab1578) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2991 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2992 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n2990
