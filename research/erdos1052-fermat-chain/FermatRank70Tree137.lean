import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets03
import FermatRank62Sets18
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets09
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree136

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4426 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4427 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4434 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4418 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1476) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4419 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4426 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4446 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab788 FermatRank64Midwindow.lab788) : False:=by
  exact _c.finish FermatRank64Midwindow.lab788 FermatRank64Midwindow.lab788 h 3000000000000001 39 9581188861368935357755302433502273592281102893262258507378845083712849645074306700294809389575260604255038338084981979972911497216 4790594430684495701363544063242418618121419601529276161011099991343644646209464911954159609306929041697439881400981604610469469787 [6667259411285478,6888866974852326,7138979979131386,7423476464907352,7749969887787031,8128500604494967,8572586621360977,9100872013276639,9739811167771892,10528237052954710]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4447 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab308 lab308) : False:=by
  exact _c.finish lab308 lab308 h 3000000000000001 40 4790594430684467678877651216751136796140551446631129253689422541856424822537153350147404694787630302127519169042490989986455748608 2395297215342249509852608410593142933583261995395985414649845636391125757053657607667574790316702510542862209120190417453148906313 [6114190087235634,6281381681831382,6467543784469996,6676099340995890,6911347488667022,7178763078562950,7485428083489661,7840668007469694,8257016722969928,8751726081750739,9349216437619500]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4445 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab308 FermatRank64Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4446 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4447 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4449 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab370 lab370) : False:=by
  exact _c.finish lab370 lab370 h 3000000000000001 40 292394679607206279228372266647408251717562954506294510112879793814479054109933676156457806078346576057587839907378600463040512 146197339803604104324619746296188041143029200104407741342326494246628054635521813833211778903667325064781187616137318927787161 [6061812320452473,6224708817448127,6405912343933043,6608692779193549,6837148026542255,7096483825656607,7393415257200575,7736756510688499,8138310634478840,8614253771718864,9187367228552970]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4450 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab244 FermatRank68Midwindow.lab244) : False:=by
  exact _c.finish FermatRank68Midwindow.lab244 FermatRank68Midwindow.lab244 h 3000000000000001 41 146197339803603139614186133323704125858781477253147255056439896907239527054966838078228903039173288028793919953689300231520256 73098669901802102796185495065000047380658401717512476213891370728247381882331090610579261601936266230468571902436861276681139 [5623089681476890,5748752117823822,5887060406368803,6040024580220097,6210104492869264,6400343105449906,6614550153153997,6857559900086549,7135600362946606,7456834612203494,7832175593651237,8276550544081588]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4448 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab244 lab370) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4449 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4450 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4444 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab244 FermatRank64Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4445 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4448 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4453 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab414 FermatRank68Midwindow.lab414) : False:=by
  exact _c.finish FermatRank68Midwindow.lab414 FermatRank68Midwindow.lab414 h 3000000000000001 40 7854930783877165216041115472253254870837090014919750257489508956481059786291997112237881146634645710254981207031808 3927465391938608801498164895734424417762355566046384535402839624910319089306209135067908101081794682779239301065637 [5997623455489687,6155327332306248,6330546150707595,6526369342526026,6746658315184974,6996303641015146,7281592408204311,7610745015044652,7994720184167866,8448458759332916,8992873189332806]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4454 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab299 lab299) : False:=by
  exact _c.finish lab299 lab299 h 3000000000000001 41 3927465391938582608020557736126627435418545007459875128744754478240529893145998556118940573317322855127490603515904 1963732695969305760984463145951710410619681529996965191760866360035791989338357523526382489634255634244383948065463 [5569148807244901,5690990485732071,5824964188387459,5972976870467612,6137357240946260,6320979183647050,6527431213973663,6761253332103517,7028274765231452,7336106566881638,7694878764089445,8118376467138931]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4452 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab299 FermatRank68Midwindow.lab414) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4453 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4454 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4456 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab349 lab349) : False:=by
  exact _c.finish lab349 lab349 h 3000000000000001 41 239713463863438879884067244636634975306307678677970894088424955947297967110961825934993931476887381294402502656 119856731931720329101003253797638846402078396170378962780130864157325669145292241712824907912742336515902564711 [5526712519401610,5645585618243011,5776196055967974,5920372501480888,6080344306084721,6258857605984624,6459334278784764,6686093417513808,6944666020598240,7242252123343644,7588401729243286,7996058725735454]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4457 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 FermatRank64Midwindow.lab197) : False:=by
  exact _c.finish FermatRank64Midwindow.lab197 FermatRank64Midwindow.lab197 h 3000000000000001 42 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965860206061591125741761235311704139104996106664841930219554563009535010060780879401079159395991168589 [5178029576309395,5271372711872056,5373074841656936,5484311435602574,5606489200823522,5741305883563454,5890829642432623,6057605896604810,6244803423778161,6456417625981455,6697558881924499,6974870655499964,7297151004343483]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4455 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 lab349) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4456 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4457 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4451 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 FermatRank68Midwindow.lab414) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4452 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4455 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4443 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 FermatRank64Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4444 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4451 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4461 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab342 FermatRank68Midwindow.lab342) : False:=by
  exact _c.finish FermatRank68Midwindow.lab342 FermatRank68Midwindow.lab342 h 3000000000000001 40 306598043563805931448169677872072754952995292584392272236123042678811188642377814409433900466408339336161226818719423359133167910912 153299021781904024697579545569508809529812162349326565997940308349844830656109198930296732114545267515800304841504892697331962182209 [5790476250753464,5931954701305062,6088545396924553,6262806312309353,6457907243020800,6677824359401711,6927614042520485,7213806441296870,7544984616031441,7932660078629026,8392638205644105]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4462 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab265 lab265) : False:=by
  exact _c.finish lab265 lab265 h 3000000000000001 41 9356629747430600935307912532717064054962014544201424323612153402063329731517877637006649794507090433842810877036115214817296384 4678314873715336289985309162541035367681622689042177563918639729725080648586218689946033958618217162259037784784119054360971227 [5354506604630051,5461669410456939,5579052163012768,5708190056989671,5850941974829828,6009580543559021,6186914030128024,6386454029636009,6612650357407905,6871226815868076,7169672273571692,7517977872322217]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4460 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab265 FermatRank68Midwindow.lab342) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4461 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4462 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4464 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab302 lab302) : False:=by
  exact _c.finish lab302 lab302 h 3000000000000001 41 251357785084069286913315695112104155866786880477432008239664286607393913161343907591612196692308662728159398625017856 125678892542035614668335169989851831718694042122372436819779870176422276805038545053174974214802273958033023931188159 [5305573145938157,5409506588634244,5523252863552383,5648270537301186,5786322311138264,5939558651784384,6110630624352712,6302844558714192,6520377836053272,6768585961039356,7054449390455854,7387240417196440]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4465 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab124 FermatRank68Midwindow.lab124) : False:=by
  exact _c.finish FermatRank68Midwindow.lab124 FermatRank68Midwindow.lab124 h 3000000000000001 42 7670830843630044156290151828372319209801845717695068610829598590313534947550778429919805807260396201420880084992 3835415421815054590692366979387294346000609453449115952560704503427960129245411727368910999005365471096176919077 [4954624018663122,5034630603233665,5121466371677387,5216044691386294,5319449407353518,5432976562930587,5558189003465493,5696988755730016,5851714321684196,6025273500819042,6221327858208040,6444553890255378,6701020862252652]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4463 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab124 lab302) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4464 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4465 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4459 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab124 FermatRank68Midwindow.lab342) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4460 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4463 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4469 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab343 FermatRank68Midwindow.lab343) : False:=by
  exact _c.finish FermatRank68Midwindow.lab343 FermatRank68Midwindow.lab343 h 3000000000000001 40 4790594430684467678877651216751136796140551446631129253689422541856424822537153350147404694787630302127519169042490989986455748608 2395297215342250385992885140190290434471980205927789263360570095387810201660516604045763487525193293791157498463976022720693657169 [5790443633700068,5931919593226034,6088507437520495,6262765063447530,6457862165848358,6677774782736752,6927559118338142,7213745080649997,7544915394477058,7932581092602956,8392546847006613]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4470 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab282 lab282) : False:=by
  exact _c.finish lab282 lab282 h 3000000000000001 41 146197339803603139614186133323704125858781477253147255056439896907239527054966838078228903039173288028793919953689300231520256 73098669901802129533864838619620528065529635911687283074862635904659613814263887050412103782554309978422866885315612770420107 [5354479394448073,5461640392481258,5579021107949932,5708156692129649,5850905972900197,6009541507893198,6186871474625440,6386407351222994,6612598797469863,6871169405073834,7169607751010297,7517904563677697]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4468 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab282 FermatRank68Midwindow.lab343) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4469 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4470 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4472 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab304 lab304) : False:=by
  exact _c.finish lab304 lab304 h 3000000000000001 41 3927465391938582608020557736126627435418545007459875128744754478240529893145998556118940573317322855127490603515904 1963732695969306479269148924986788839600114257428805619132531979846599547057836730259038292586774774316878938931119 [5305546430816145,5409478122294766,5523222426580346,5648237869232160,5786287100048352,5939520520480644,6110589111778729,6302799094495052,6520327704998902,6768530252606978,7054386925088605,7387169636041702]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4473 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab142 FermatRank68Midwindow.lab142) : False:=by
  exact _c.finish FermatRank68Midwindow.lab142 FermatRank68Midwindow.lab142 h 3000000000000001 42 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965860227981900139994557151226688756388089134021416324811931560500794845756044750813119229292654371957 [4954601275612596,5034606546986144,5121440856118314,5216017546105824,5319420432183296,5432945520905151,5558155611644447,5696952673071987,5851675132790900,6025230693788942,6221280793918544,6444501758889343,6700962620356793]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4471 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab142 lab304) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4472 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4473 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4467 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab142 FermatRank68Midwindow.lab343) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4468 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4471 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4476 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab307 FermatRank68Midwindow.lab474) : False:=by
  exact _c.finish lab307 FermatRank68Midwindow.lab474 h 2887385612654527 41 37426518989722403741231650130868256219848058176805697294448613608253318926071510548026599178028361735371243508144460859269185536 18713259494861350220267821629195392051784112380145938147956538420544786132433655555066912200337331952587083952809294123038884759 [5171860054697580,5276222593004045,5390576856398658,5516429908031180,5655607938547880,5810345458706164,5983406177141471,6178249521684453,6399264262205396,6652103051952357,6944172692717234,7285371804713004]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n4476
