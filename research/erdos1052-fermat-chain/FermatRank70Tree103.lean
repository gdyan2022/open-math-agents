import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets16
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets07
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Sets06
import FermatRank70Tree102

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3351 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab589 FermatRank64Midwindow.lab589) : False:=by
  exact _c.finish FermatRank64Midwindow.lab589 FermatRank64Midwindow.lab589 h 3000000000000001 40 902602170648365147407197399806765080163960341402167943073113887997000936010259644141863988275699492793445221442083143951441731780608 451301085324185715948120326477382272387819089798123097477151458403818489459718841622854983796837842858150297477177436239195494671159 [5744951829408501,5882973004721938,6035608949173923,6205310721781533,6395109929408423,6608801427976138,6851199654409291,7128505701837272,7448845287695113,7823078242246604,8266054082168144]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3352 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab98 FermatRank66Midwindow.lab98) : False:=by
  exact _c.finish FermatRank66Midwindow.lab98 FermatRank66Midwindow.lab98 h 3000000000000001 41 739978898068314500947073273366355134188838013948668410527318900146786974593530270276084345217996714690983761127931904 369989449034160129902711397817823067411590818820985472963046121334899178195924828594994694983054508727663006893649609 [5268255091448453,5369754873376504,5480763994625129,5602684503300855,5737208315692397,5886396210667385,6052784146128066,6239528596912042,6450608711961423,6691113012521041,6967654968667327,7288990518062430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3350 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab98 FermatRank64Midwindow.lab589) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3351 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3352 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3354 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab166 FermatRank66Midwindow.lab166) : False:=by
  exact _c.finish FermatRank66Midwindow.lab166 FermatRank66Midwindow.lab166 h 3000000000000001 41 1762894864547588178529682421497588047195235041801109263814675562494142453145038367464578102100975571862197698129068640530159632384 881447432273801290172962761299707892656046366781518595988427521618717625911253144136070986672061550856399608477489203706163996343 [5018720432645108,5104593322990647,5198096565068455,5300294451271893,5412458857374191,5536122446556630,5673149121115914,5825828617675835,5997005483490024,6190257952531207,6410150797238900,6662600490279000]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3355 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab220) : False:=by
  exact _c.finish FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab220 h 3000000000000001 42 1445271285289676759662252487043662371462574245993492989311169726849193309752988809132977236753899833380827658452992 722635642644844875777373762103162269938414772775915865880365611886872119473714480121463636136517566116387342641993 [4672251868259731,4736649189037443,4806204955185531,4881564840692523,4963486968474246,5052867504496826,5150773575762601,5258486079654372,5377556035023607,5509879750716229,5657800574631414,5824248875802424,6012938140050272]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3353 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank66Midwindow.lab166) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3354 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3355 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3349 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank64Midwindow.lab589) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3350 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3353 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3341 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab1298) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3342 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3349 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3333 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab220 FermatRank62Midwindow.lab1315) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3334 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3341 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab385 FermatRank66Midwindow.lab385) : False:=by
  exact _c.finish FermatRank66Midwindow.lab385 FermatRank66Midwindow.lab385 h 3000000000000001 38 3785787894759120531230597682799114002792019515784478612303333872881373013911576066462796693480719485421518466075415099008107861374331256832 1892893947379569428683661925923500681078422753053634126796156499341379722946763562302028178745438470253072731527896010331428240094845522381 [7849987269571146,8208652684151935,8624602294241214,9112750859892646,9693682904083455,10396629804946641,11264542861944080,12363212774718194,13798778299735868]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3362 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab248 FermatRank68Midwindow.lab248) : False:=by
  exact _c.finish FermatRank68Midwindow.lab248 FermatRank68Midwindow.lab248 h 3000000000000001 39 1892893947379560265615298841399557001396009757892239306151666936440686506955788033231398346740359742710759233037707549504053930687165628416 946446973689785369925282931720842922712849945781385613419782931516531996042365296146854808530358573722667979005082848557321755385085911919 [7048043324006033,7307527425859009,7602556438146924,7940970947010832,8333100544025597,8792836640816440,9339312517068026,9999633360040922,10813510904867555,11841556831945496]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3360 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab248 FermatRank66Midwindow.lab385) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3361 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3362 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3364 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab370 FermatRank68Midwindow.lab370) : False:=by
  exact _c.finish FermatRank68Midwindow.lab370 FermatRank68Midwindow.lab370 h 3000000000000001 39 3103696452083523784580313218773596804748780037256955708948375772161269194685542386740061673485224492415251953233929296674816 1551848226041770676683135434248483453003482779789287507045668235418428143824771062190442693349787326480070250736506419450931 [6889728289879563,7133113131479809,7408988703567186,7724326367424988,8088245525544381,8512909998167286,9014914142712532,9617502161113018,10354269943104887,11275649622042301]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3365 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab69 FermatRank66Midwindow.lab69) : False:=by
  exact _c.finish FermatRank66Midwindow.lab69 FermatRank66Midwindow.lab69 h 3000000000000001 40 1551848226041761892290156609386798402374390018628477854474187886080634597342771193370030836742612246207625976616964648337408 775924113020885875807503602466016468353117120373445169620925025981888083068295903827226812651894971502330218838702066548369 [6295961435728668,6478463714055982,6682361539850481,6911651631235212,7171392263126759,7468080781134669,7810204554330085,8209066037569615,8680055432988376,9244682406416526,9933953335533988]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3363 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab69 FermatRank68Midwindow.lab370) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3364 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3365 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3359 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab69 FermatRank66Midwindow.lab385) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3360 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3363 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab294 FermatRank68Midwindow.lab294) : False:=by
  exact _c.finish FermatRank68Midwindow.lab294 FermatRank68Midwindow.lab294 h 3000000000000001 39 121145212632291856999379125849571648089344624505103315593706683932203936445170434126809494191383023533488590914413283168259451563978600218624 60572606316146285828817279420624918290785224923049956132632865475942067313593010687012422769752448614842035309872639992763826427064953539767 [6611080550377001,6827344506138761,7071162291250779,7348158069420930,7665598388366806,8033038911906805,8463302878691735,8974008354488400,9590040414213020,10347728755239008]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab125 FermatRank68Midwindow.lab125) : False:=by
  exact _c.finish FermatRank68Midwindow.lab125 FermatRank68Midwindow.lab125 h 3000000000000001 40 99318286466672761106570023000755097751960961192222582686348024709160614229937356375681973551527183757288062503485737493594112 49659143233336714213830108408174919852927097831068395253436902264680875361842434161570043396963966983920717883717841173644617 [5953253264501356,6107413423743490,6278554336253821,6469645176315372,6684390196710043,6927471216106358,7204892876779708,7524485350008852,7896655147169696,8335539699582578,8860843975151792]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3367 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab125 FermatRank68Midwindow.lab294) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3368 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3369 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3371 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab203 FermatRank68Midwindow.lab460) : False:=by
  exact _c.finish lab203 FermatRank68Midwindow.lab460 h 2887385612654527 40 14788233963902814575119522198434039073406326233533119579309897940942863335592094009620299583909060489927806508107090230500421333493481472 7394116981951458446032709915929906930157242846019708698931189806314189571721346297957314428481541022772900042869941682347945516096970417 [5781342996182987,5933839011464211,6103300456166400,6292725238756660,6505861811266653,6747459730237792,7023627775590503,7342357644683461,7714309990422196,8154030095383395,8681894612450304]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 lab485) : False:=by
  exact _c.finish FermatRank64Midwindow.lab131 lab485 h 2887385612654527 41 12123814265951264783516848510834362518549922020534983238079592860004957791740399948203365912051658173497077942320036315136 6061907132975679302651370102730984000436473291648812514196147207244032073282161322587794879733574906460315670153123282767 [5298091271443260,5411034370555379,5535080569579481,5671951775340974,5823745356245623,5993042379235091,6183055580271194,6397835194455090,6642560880960309,6923964904983118,7250961006991233,7635605877199242]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 FermatRank68Midwindow.lab460) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3371 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3372 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3366 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 FermatRank66Midwindow.lab439) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3367 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3370 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3358 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab131 FermatRank62Midwindow.lab1923) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3359 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3366 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3375 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab220 FermatRank66Midwindow.lab373) : False:=by
  exact _c.finish lab220 FermatRank66Midwindow.lab373 h 1443671237959933 40 236611743422445033201912355174944625174501219736529913268958367055085813369473504153924793342544967838844904129713443688006741335895703552 118305871711223381391699740238756571671575426204490588709511197500358970538835325299597573912669965174506559773165240477071686804645719479 [5472115542025456,5893812813529976,6414118935163966,7072201034129860,7931134400973551,9099430012447092,10780931730915008,13408977263182105,18095869727657454,28818956972826709,78328498148549721]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3376 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab55 lab343) : False:=by
  exact _c.finish FermatRank66Midwindow.lab55 lab343 h 1443671237959933 41 193981028255220236536269576173349800296798752328559731809273485760079324667846399171253854592826530775953247077120581042176 96990514127610906763729405552291728221256967123481820538165654658394957355304578262038833533983145883776143644006552953929 [5043288898983993,5378558333222986,5782696396496475,6279351697730892,6904399890542615,7715018904346190,8808256280547089,10363116872069597,12750234304491572,16882006769617103,25772536570524364,58805969625150429]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3374 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab55 FermatRank66Midwindow.lab373) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3375 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3376 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3379 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab289 FermatRank68Midwindow.lab289) : False:=by
  exact _c.finish FermatRank68Midwindow.lab289 FermatRank68Midwindow.lab289 h 3000000000000001 40 15143151579036482124922390731196456011168078063137914449213335491525492055646304265851186773922877941686073864301660396032431445497325027328 7571575789518299178268679849096711022508250821787256024549183120756204420408795210045374336333909127878287453883398719265798717416018054847 [5211370962394254,5311766572282822,5421711586405725,5542636514941482,5676272607540504,5824735268935035,5990636869409580,6177241789062381,6388683370110320,6630273672623205,6908955902838645]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3380 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab117 FermatRank68Midwindow.lab117) : False:=by
  exact _c.finish FermatRank68Midwindow.lab117 FermatRank68Midwindow.lab117 h 3000000000000001 41 12414785808334095138321252875094387218995120149027822835793503088645076778742169546960246693940897969661007812935717186699264 6207392904167100303147416686644436602194440221361340721380299282215709100881184256431274804132487747686091223542557326373697 [4826168559626343,4900748499868811,4981679437628638,5069808697707208,5166141349038969,5271878705058838,5388468678813823,5517672481781347,5661654209090317,5823103028740457,6005402712464816,6212871384821912]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab117 FermatRank68Midwindow.lab289) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3379 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3380 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab183 FermatRank68Midwindow.lab458) : False:=by
  exact _c.finish lab183 FermatRank68Midwindow.lab458 h 2887385612654527 41 1848529245487851821889940274804254884175790779191639947413737242617857916949011751202537447988632561240975813513386278812552666686685184 924264622743933947559083847100162901721894976465194119814291178935910014134649936039400693020477156938170408827873431644841782283291497 [4715275487453887,4791101925920750,4873491652738180,4963335360775186,5061692544756342,5169833478753682,5289294376022653,5421950827570924,5570116999255398,5736681782432694,5925299021879897,6140658655992704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab305 lab482) : False:=by
  exact _c.finish FermatRank62Midwindow.lab305 lab482 h 2887385612654527 42 1515476783243908097939606063854295314818740252566872904759949107500619723967549993525420739006457271687134742790004539392 757738391621961258829792006937297607620465787257591059887799873474075423224135039527572489874650543657771568613585117847 [4414095765630363,4471765368017951,4533962800543666,4601243094110074,4674255860042703,4753766332843875,4840682292618752,4936088877475554,5041294122067944,5157889286664927,5287829901967356,5433546332363377,5598097211452074]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3383
