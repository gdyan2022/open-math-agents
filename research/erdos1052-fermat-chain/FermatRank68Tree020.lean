import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import FermatErasedOrdinaryContext
import FermatMiddle16Sets00
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank64NineGate
import FermatRank66Sets02
import FermatRank66Sets05
import FermatRank68Sets05
import FermatRank68Tree019

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n687 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set384) : False:=by
  have cap:(FermatRank56Midwindow.set384:Finset ℕ).card<16:=by decide +kernel
  exact (not_lt_of_ge _card) ((Finset.card_le_card h.upper).trans_lt cap)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n685 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatMiddleCardQuota.l11) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n686 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n687 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n683 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n684 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n685 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n675 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n676 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n683 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n692 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab419 FermatRank58Midwindow.lab57) : False:=by
  exact _c.finish lab419 FermatRank58Midwindow.lab57 h 2325376196328721 41 16620459637496455699908215023387487158673981281923133884213179726337898764590404510645940171033442764916571242496 8310229818748281561381792862930033986554368938837976334207771259426931668836917959932713935448836938996141839633 [6343518265138281,6629923251702421,6960290508126927,7345583575480429,7800742044577548,8346663717343543,9013503879978200,9846439914974608,10916356216383010,12341161599681168,14332537149958777,17312291074435183]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n693 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab182 lab434) : False:=by
  exact _c.finish FermatRank66Midwindow.lab182 lab434 h 2325376196328721 42 2077557454687056962488526877923435894834247660240391735526647465792237345573800563830742521379180345614571405312 1038778727343535842423036492554196533769167531938562816137401337002309966450428153998717634509975515714895625929 [5926864146831510,6159541031006963,6424358947352925,6728471743363083,7081326442939618,7495662147573615,7989080909662262,8586612987324884,9325097460222464,10261077415553187,11486007189882213,13158114450245004,15576949046935986]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n691 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab182 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1604910353022967∈X
  · exact n692 _c _card _cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n693 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n695 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab418 FermatRank66Midwindow.lab402) : False:=by
  exact _c.finish lab418 FermatRank66Midwindow.lab402 h 2325376196328721 42 13625924917850519188812595472056210062550116290877980374553019018824299583770833567148533453160448 6812962458925309214020543785186343281008754101263383728032523040824839709061706570394603601004783 [5766760335055336,5982710769011668,6227577990100818,6507586913533827,6830887290519266,7208360024229104,7654865868705766,8191248173697606,8847680356589557,9669544228007072,10728393380882013,12143998189329174,14133187857473842]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n696 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab458 lab430) : False:=by
  exact _c.finish FermatRank60Midwindow.lab458 lab430 h 2325376196328721 43 1703240614731314898601574434007026257818764536359747546819127377353037447971354195893566681645056 851620307365664182386759323197223823734201164813393536934115306275159227532764648855295894957879 [5438765132129816,5617850900035576,5818796517064833,6045864573748484,6304502956103084,6601787618869812,6947079865008003,7353030020455499,7837160993728615,8424464244098715,9151853351061506,10076235967436656,11290171120086275,12954972281096261]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n694 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab458 FermatRank66Midwindow.lab402) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1604910353022967∈X
  · exact n695 _c _card _cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n696 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n690 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n691 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n694 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n698 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l5 FermatRank60Midwindow.lab1240) : False:=by
  exact _c.finish FermatMiddleCardQuota.l5 FermatRank60Midwindow.lab1240 h 1604910353022967 43 3869752315221460466251758631176195842836513482481970890474780398965323987554387308341902720516883480576 1934876157610750818463916750260996859064048982424480819504000993710770941153671517356920965191012073161 [4041695823792775,4193286236798946,4364988415089495,4561089119306653,4787186567509663,5050733490748717,5361874400149523,5734781484525260,6189873765609137,6757685202175553,7486013258187900,8454128018380833,9803780922467970,11815872779665992]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n700 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l9 FermatMiddleCardQuota.l20) : False:=by
  exact _c.finish FermatMiddleCardQuota.l9 FermatMiddleCardQuota.l20 h 2325376196328721 43 25380262952019496241235352069244179991167255287762694758461823722020349621345910368763904 12690131476009885628841130586227244733579561329825668805497435622458420299524013671057647 [3968312874384407,4036210107700371,4109961206209819,4190357325348175,4278338913453755,4375032670209193,4481800056158557,4600301796655766,4732584890589059,4881201849726975,5049377014272211,5241243155450635,5462185645899492,5719355930227694]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n702 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l16 FermatMiddleCardQuota.l16) : False:=by
  exact _c.finish FermatMiddleCardQuota.l16 FermatMiddleCardQuota.l16 h 3000000000000001 43 6345065738004874060308838017311044997791813821940673689615455930505087405336477592190976 3172532869002472019667173404568216921042664971441392240139480991152134211985039383441071 [3898851473716714,3926864712877476,3956680219180718,3988477700184129,4022461576838421,4058865382975719,4097957139333906,4140045963620269,4185490261509851,4234707958025313,4288189387952838,4346513688031101,4410369853373542,4480584083561998]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab24) : False:=by
  have cap:(FermatRank58Midwindow.lab24:Finset ℕ).card<16:=by decide +kernel
  exact (not_lt_of_ge _card) ((Finset.card_le_card h.upper).trans_lt cap)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n701 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatMiddleCardQuota.l16) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n702 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n703 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n699 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatMiddleCardQuota.l20) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1604910353022967∈X
  · exact n700 _c _card _cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n701 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n697 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n698 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n699 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n689 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n690 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n697 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n707 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab723 FermatRank60Midwindow.lab723) : False:=by
  exact _c.finish FermatRank60Midwindow.lab723 FermatRank60Midwindow.lab723 h 3000000000000001 42 15850747342666803411046344088212146684498536506338807890565355187936902385771992564175204912157187041656832 7925373671333462746987955350775282654110990745370633250084401077750797141833922874179226100463343367629611 [5453107905874433,5564077686041322,5685562893949319,5819132521073844,5966684038763765,6130534108019236,6313541105931264,6519273296883879,6752243799812604,7018245498366211,7324839273762589,7682084214800442,8103662319561460]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n708 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab474) : False:=by
  exact _c.finish FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab474 h 3000000000000001 43 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369202734231332017725628080089998000241381926475503852067966356483146237963304661 [5045847817311199,5129128906018222,5219478024194144,5317834837172462,5425313300161253,5543244032423320,5673229685967495,5817218208226585,5977601129596243,6157347450416604,6360189136834290,6590883028009960,6855588583845994,7162426005390726]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n706 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n707 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n708 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l6 FermatRank60Midwindow.lab1254) : False:=by
  exact _c.finish FermatMiddleCardQuota.l6 FermatRank60Midwindow.lab1254 h 1899534375366751 43 60464879925335319785183728612128060044320523163780795163668443733833187305537301692842230008076304384 30232439962667986302774069077134592597739926301744736490451436645236145320485708212189038945340142299 [3982703326268115,4089484985338410,4207805195340430,4339641013237690,4487448530601331,4654317314440849,4844188716363509,5062171145700482,5315006568752219,5611780215428371,5965035497660094,6392592444202084,6920648427400432,7589356604655208]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n712 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l12 FermatMiddleCardQuota.l12) : False:=by
  exact _c.finish FermatMiddleCardQuota.l12 FermatMiddleCardQuota.l12 h 3000000000000001 43 1586266434501218515077209504327761249447953455485168422403863982626271851334119398047744 793133217250618053441736538461162245204808932087610386029137994462773248097717398805609 [3877342420760662,3904529798741294,3933456044303173,3964293491982193,3997238027157333,4032513251361485,4070375564045220,4111120404992923,4155089978898981,4202682889587735,4254366258324361,4310691107019190,4372312080797837,4440013008469189]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l17 FermatMiddleCardQuota.l17) : False:=by
  exact _c.finish FermatMiddleCardQuota.l17 FermatMiddleCardQuota.l17 h 3000000000000001 43 99141652156326157192325594020485078090497090967823026400241498914141990708382462377984 49570826078163633119076140991463575532672575745584171400958555314556962888703003246989 [3843926860491691,3869846442705798,3897408613586276,3926774625020487,3958127549597937,3991676100837268,4027659285119867,4066352104534604,4108072598448281,4153190605369285,4202138756239522,4255426391547898,4313657351583079,4377552958537827]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab27) : False:=by
  have cap:(FermatRank58Midwindow.lab27:Finset ℕ).card<16:=by decide +kernel
  exact (not_lt_of_ge _card) ((Finset.card_le_card h.upper).trans_lt cap)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n713 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab27 FermatMiddleCardQuota.l17) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n714 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n711 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab27 FermatMiddleCardQuota.l23) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n712 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n713 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank60Midwindow.lab1254) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n710 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n711 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n705 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab65) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n706 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n709 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n719 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab727 FermatRank60Midwindow.lab727) : False:=by
  exact _c.finish FermatRank60Midwindow.lab727 FermatRank60Midwindow.lab727 h 3000000000000001 42 66482852982336744214165325194564559687378949662682887290629831526184501424253011499890318663880538237569417084928 33241426491168670496198911620015226646429266837464927554313404891085227392397502121619894336963639312736464587051 [4678923716051110,4743673850430781,4813618692430241,4889409499813207,4971811141943603,5061728003885488,5160237316686480,5268632522233496,5388480383442262,5521697206275564,5670652076045614,5838308979228098,6028426043332578]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n720 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab476 FermatRank60Midwindow.lab476) : False:=by
  exact _c.finish FermatRank60Midwindow.lab476 FermatRank60Midwindow.lab476 h 3000000000000001 43 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929511235106401003037957435241680500981662792779094462507326335015661277517885589414101 [4389433955582357,4438377065121705,4490894131138939,4547391458113038,4608339363819535,4674285302857328,4745870356800181,4823850143571548,4909121592343023,5002757597746111,5106052398097416,5220581759919732,5348283929166824,5491570219070539]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n720
