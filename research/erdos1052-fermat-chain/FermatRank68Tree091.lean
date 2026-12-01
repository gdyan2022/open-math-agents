import BinaryChildSieveSets13
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets16
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets07
import FermatRank64Sets11
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank68Tree090

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2964 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab124 FermatRank66Midwindow.lab194) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2965 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2966 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2960 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab124 FermatRank62Midwindow.lab1298) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2961 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2964 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2968 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab98 FermatRank64Midwindow.lab589) : False:=by
  exact _c.finish FermatRank66Midwindow.lab98 FermatRank64Midwindow.lab589 h 1219767446077951 39 739978898068314500947073273366355134188838013948668410527318900146786974593530270276084345217996714690983761127931904 369989449034160129902711397817823067411590818820985472963046121334899178195924828594994694983054508727663006893649609 [5011267038207065,5457704237938076,6023305835772158,6763131817040995,7772338319148652,9230800358163094,11524388456921506,15658150458016322,25330197568104819,74256085459101882]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2969 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank66Midwindow.lab166) : False:=by
  exact _c.finish FermatRank62Midwindow.lab220 FermatRank66Midwindow.lab166 h 1219767446077951 40 1445271285289676759662252487043662371462574245993492989311169726849193309752988809132977236753899833380827658452992 722635642644844875777373762103162269938414772775915865880365611886872119473714480121463636136517566116387342641993 [4449763684056887,4773904801784371,5170360236539836,5666367757719390,6304808272667715,7157318738925035,8353252185388075,10152463607725819,13165396768681923,19245265626667847,37928719494057718]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2967 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank64Midwindow.lab589) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2968 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2969 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2959 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab1298) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n2960 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2967 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2951 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab1315) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2952 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2959 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2974 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab248 FermatRank66Midwindow.lab385) : False:=by
  exact _c.finish lab248 FermatRank66Midwindow.lab385 h 1443671237959933 37 1892893947379560265615298841399557001396009757892239306151666936440686506955788033231398346740359742710759233037707549504053930687165628416 946446973689785369925282931720842922712849945781385613419782931516531996042365296146854808530358573722667979005082848557321755385085911919 [6686605204826237,7436830044856875,8437610749827483,9839627899231260,11944677730353546,15458502134410653,22506501485234275,43814726456236591]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2975 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab69 lab370) : False:=by
  exact _c.finish FermatRank66Midwindow.lab69 lab370 h 1443671237959933 38 1551848226041761892290156609386798402374390018628477854474187886080634597342771193370030836742612246207625976616964648337408 775924113020885875807503602466016468353117120373445169620925025981888083068295903827226812651894971502330218838702066548369 [5981163363942235,6536408890398559,7246490430619808,8186667958686145,9490406631188494,11419132943956678,14563936297684220,20604445342893332,36952583478835137]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2973 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab69 FermatRank66Midwindow.lab385) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2974 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2975 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2977 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab125 lab294) : False:=by
  exact _c.finish lab125 lab294 h 1219767446077951 38 99318286466672761106570023000755097751960961192222582686348024709160614229937356375681973551527183757288062503485737493594112 49659143233336714213830108408174919852927097831068395253436902264680875361842434161570043396963966983920717883717841173644617 [5655590601276289,6272050778562796,7087509140823010,8216868759450140,9884578020506519,12596028913670697,17777334255299651,31625666286812131,187046298831291691]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2978 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 lab460) : False:=by
  exact _c.finish FermatRank64Midwindow.lab131 lab460 h 1219767446077951 39 12123814265951264783516848510834362518549922020534983238079592860004957791740399948203365912051658173497077942320036315136 6061907132975679302651370102730984000436473291648812514196147207244032073282161322587794879733574906460315670153123282767 [5039647794787491,5492275846373838,6066588960441477,6819278567615550,7848726060266149,9341957966519194,11703515487687442,16001302560882408,26270990789236442,83291598967609790]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2976 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 FermatRank66Midwindow.lab439) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2977 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2978 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2972 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 FermatRank62Midwindow.lab1923) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2973 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2976 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2980 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab55 FermatRank66Midwindow.lab373) : False:=by
  exact _c.finish FermatRank66Midwindow.lab55 FermatRank66Midwindow.lab373 h 1219767446077951 39 193981028255220236536269576173349800296798752328559731809273485760079324667846399171253854592826530775953247077120581042176 96990514127610906763729405552291728221256967123481820538165654658394957355304578262038833533983145883776143644006552953929 [4797274806350627,5198509764924183,5701114802396139,6349060373480346,7216045579128722,8435733309269551,10278308092128910,13384547395092139,19732800853967806,39938232491762836]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2982 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab117 lab289) : False:=by
  exact _c.finish lab117 lab289 h 1219767446077951 39 12414785808334095138321252875094387218995120149027822835793503088645076778742169546960246693940897969661007812935717186699264 6207392904167100303147416686644436602194440221361340721380299282215709100881184256431274804132487747686091223542557326373697 [4590745703059204,4950802414274541,5396972850687076,5964346494356647,6710073520039291,7733934767089025,9227203739448154,11608701100023582,16006405798139491,26860150402062153]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2983 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab305 lab458) : False:=by
  exact _c.finish FermatRank62Midwindow.lab305 lab458 h 1219767446077951 40 1515476783243908097939606063854295314818740252566872904759949107500619723967549993525420739006457271687134742790004539392 757738391621961258829792006937297607620465787257591059887799873474075423224135039527572489874650543657771568613585117847 [4203900729171774,4485262049041503,4825203370033044,5244145201751623,5773247136256103,6462536061098153,7397733767759149,8739004766839670,10824175380422739,14509597416023353,22784432507455832]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2981 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab305 FermatRank66Midwindow.lab438) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2982 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2983 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2979 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab305 FermatRank64Midwindow.lab883) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2980 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2981 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2971 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab305 FermatRank62Midwindow.lab1923) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n2972 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2979 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2987 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab106 lab410) : False:=by
  exact _c.finish lab106 lab410 h 1219767446077951 38 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068320938187076388705361298990954621371055815238700362570516787655937244409634753003468634126009912891219473 [4368207199512174,4695793405676482,5099464896433453,5609211824840948,6273169878502992,7173789811207496,8465047232506338,10471479340131755,14014802783154824]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2988 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab64 lab399) : False:=by
  exact _c.finish lab64 lab399 h 1219767446077951 39 2890542570579353519324504974087324742925148491986985978622339453698386619505977618265954473507799666761655316905984 1445271285289691076518914698172210908132314675512962386917713495894114467797256322086119685799461369960293674303121 [3937008063723445,4182179656160799,4475981856502158,4834476711529158,5281674809657415,5855146267786831,6617166131105679,7679015820851892,9260995609388936,11869230157978337]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2986 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab64 lab410) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2987 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2988 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2990 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab97 lab299) : False:=by
  exact _c.finish lab97 lab299 h 980756872896511 39 11562170282317414077298019896349298971700593967947943914489357814793546478023910473063817894031198667046621267623936 5781085141158765338453081116446734524925013588509066448213366005166519181388479104715104595349858919619267681906639 [3867291221595932,4191966787421196,4598937461586267,5124032957090857,5827413414756174,6818444500196316,8318935139428659,10857641088972325,16082070581679368,33039946242994643]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2991 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab16 lab466) : False:=by
  exact _c.finish FermatRank66Midwindow.lab16 lab466 h 980756872896511 40 22582363832651199369722695110057224554102722593648327957987026982018645464890450142702769324279684896575432163328 11291181916325727177621495356219937376688895008849518322386759837358897720377414678612063526127666339757176340303 [3542532737776157,3796826630141078,4107168963589705,4494385072705788,4991075871597572,5651311164073302,6571785113046171,7944127935974827,10209319899043644,14658802635336158,27393518269930718]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2989 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab16 lab469) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2990 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2991 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2985 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab16 FermatRank62Midwindow.lab1940) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2986 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2989 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2994 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab102 lab408) : False:=by
  exact _c.finish lab102 lab408 h 1219767446077951 39 184994724517078625236768318341588783547209503487167102631829725036696743648382567569021086304499178672745940281982976 92497362258540281579826289810975039501830788375268099784599098781837135745447899949114342509104318555781926999041993 [3722952195239884,3935487357387922,4187462157449483,4490977435116613,4863648357941821,5332149361746980,5938897250600065,6755674479544905,7914360866518158,9686474929079374]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2995 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab44 lab378) : False:=by
  exact _c.finish lab44 lab378 h 1219767446077951 40 361317821322419189915563121760915592865643561498373247327792431712298327438247202283244309188474958345206914613248 180658910661211705475883363097704407668017624555616537341375280855351183542550385904482307917287419866145121625161 [3423972729860845,3590331195539079,3783850818628111,4011774746220541,4284172792975759,4615469413608099,5027082964033703,5552249259024675,6245475942900351,7202802404446706,8610663720404629]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2993 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab44 lab408) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2994 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2995 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2997 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab86 lab297) : False:=by
  exact _c.finish lab86 lab297 h 980756872896511 40 1445271285289676759662252487043662371462574245993492989311169726849193309752988809132977236753899833380827658452992 722635642644846950950711242860783223435076884792066719400850214692298760839435865453783343336256006097857891806999 [3372421236122107,3597356609004614,3868994566473652,4203565046434186,4625803493046094,5175362680208137,5920054496225807,6986241805895305,8639427825769956,11548512886984666,18021182684395025]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2998 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s524 lab464) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s524 lab464 h 980756872896511 41 2822795479081399921215336888757153069262840324206040994748378372752330683111306267837846165534960612071929020416 1411397739540718404320023058797981394475104917300190854797229965468062620506243475760219857596364569733303952023 [3137508664663796,3320033196026754,3536307848480072,3796647209821622,4116045685924675,4517171155123842,5035993792931027,5733221570478671,6719981956876816,8223881226045325,10795803646535943,16199881487572952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n2998
