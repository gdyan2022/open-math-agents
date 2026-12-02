import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets01
import FermatRank60Sets12
import FermatRank62Sets00
import FermatRank62Sets02
import FermatRank62Sets04
import FermatRank62Sets18
import FermatRank62Sets19
import FermatRank64NineGate
import FermatRank66Sets01
import FermatRank66Sets04
import FermatRank68Sets02
import FermatRank68Sets04
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree161

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5204 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab85 FermatRank60Midwindow.lab995) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n5205 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5212 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5241 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1516 FermatRank62Midwindow.lab1516) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1516 FermatRank62Midwindow.lab1516 h 3000000000000001 40 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539339443836957557022372217234327424438213222024856261363978658777967340035281853312600367760623902699306986313 [10296834056760934,10981721213628070,11808494088799774,12826338472746946,14110144549025760,15779821691400109,18040109793948568,21271715163250452,26272092069971353,35040554564739982,54411319624325666]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5242 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab158 FermatRank66Midwindow.lab158) : False:=by
  exact _c.finish FermatRank66Midwindow.lab158 FermatRank66Midwindow.lab158 h 3000000000000001 41 205231104533707917980755647238466515334625695271809494042653896065037979837637712933908416128388616167535564013996867584 102615552266854428699489782508612237367669122166710993276774738987147795681193788393178116122946933846938263142223450337 [8957113106439510,9424994421405104,9972636596618558,10622335595894875,11405551266231833,12368154575018874,13579746627348299,15151283275746069,17271148047717405,20286963207912321,24918926228210826,32941656708538642]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5240 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab158 FermatRank62Midwindow.lab1516) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n5241 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5242 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5244 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab331 FermatRank66Midwindow.lab331) : False:=by
  exact _c.finish FermatRank66Midwindow.lab331 FermatRank66Midwindow.lab331 h 3000000000000001 41 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948138316175126243808776768586747040099402442571883281399738049009693245557339833389978970145463 [8715027445329951,9150838207878267,9658603213703776,10257745840165924,10975371582963474,11850482723294613,12941309755773435,14338826585376866,16193529890800081,18773640120955851,22608194067200457,28905885267250122]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5245 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab162 FermatRank62Midwindow.lab162) : False:=by
  exact _c.finish FermatRank62Midwindow.lab162 FermatRank62Midwindow.lab162 h 3000000000000001 42 168254289121757853205680961471878200154859556575949053397220698948394325251743502008402105412337472110592 84127144560879380653535390308562555421508078523559003924904543707749978428782374492617915996483213798687 [7781818442675488,8096585955223409,8455713197940235,8869288356422917,9350709500229863,9918163320254849,10596974429553113,11423488219042305,12451797744606950,13766082910300372,15504907019561834,17913593231946110,21471574686685931]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5243 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab162 FermatRank66Midwindow.lab331) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n5244 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5245 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5239 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab162 FermatRank62Midwindow.lab1516) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5240 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5243 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5249 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1522 FermatRank62Midwindow.lab1522) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1522 FermatRank62Midwindow.lab1522 h 3000000000000001 40 27545652565444776166987370695516449892290620549802612739234541020197537887517542717105401772830876363070690761157219766241329152 13772826282722459138642792733813645837049365602445162790357804394502818614846006779504378002555164679355312102619052066533397833 [7753316377906691,8081646485603003,8458700206452920,8896192530818918,9409921306004640,10021715675845826,10762618068015698,11678318318338668,12838948322681706,14357949664254438,16431609606642488]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5250 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab204 FermatRank68Midwindow.lab204) : False:=by
  exact _c.finish FermatRank68Midwindow.lab204 FermatRank68Midwindow.lab204 h 3000000000000001 41 860801642670149255218355334234889059134081892181331648101079406881173058984923209909543805400964886345959086286163117695041536 430400821335077146211974364753022336930158340167029221951341107308216309757347355273034130331852115044908023891092375265454817 [7006437735190310,7248441308349332,7521560171031778,7832207518093779,8188689000541982,8601956374850582,9086752479409809,9663407056473911,10360760215357193,11221136181795360,12309266931728828,13729383557815406]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5248 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab204 FermatRank62Midwindow.lab1522) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n5249 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5250 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5252 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab347 FermatRank68Midwindow.lab347) : False:=by
  exact _c.finish FermatRank68Midwindow.lab347 FermatRank68Midwindow.lab347 h 3000000000000001 41 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088794721714490727981995651909241935436261407035954279405288328060597502651932855917474503007591372983 [6857436015734481,7085191627073252,7341529709989122,7632190971890645,7964563768122577,8348320911860370,8796376576555516,9326368164528098,9963032957718547,10742180419137426,11717667468991034,12974407098945760]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5253 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab329 FermatRank62Midwindow.lab329) : False:=by
  exact _c.finish FermatRank62Midwindow.lab329 FermatRank62Midwindow.lab329 h 3000000000000001 42 705709637880545450732000479425344622422328057584729418460176366482046111980688777447848984339388708623344467968 352854818940275079468517789934010016764304042059370518377296581852035805114772108968493105419087491358073787167 [6295351321791104,6468656156051730,6661201296757543,6876379144985025,7118429419973016,7392721320701283,7706156486429033,8067757727976203,8489551762809863,8987932796411446,9585843045954389,10316404564912228,11229269916921030]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5251 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab329 FermatRank68Midwindow.lab347) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n5252 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5253 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5247 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab329 FermatRank62Midwindow.lab1522) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5248 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5251 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5256 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab241 FermatRank62Midwindow.lab1529) : False:=by
  exact _c.finish lab241 FermatRank62Midwindow.lab1529 h 1443671237959903 41 820924418134831671923022588953866061338502781087237976170615584260151919350550851735633664513554464670142256055987470336 410462209067419200808838225418251553281459402079154797298846413950065982148613433973281361931057161554439530115125371489 [5001400936402597,5329762657434029,5724899933678069,6209487521024214,6817776624055972,7604063665210306,8659867615973271,10152424495040362,12423411265668802,16296624809580454,24391811828422365,51881587979107393]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5257 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab89 lab330) : False:=by
  exact _c.finish FermatRank66Midwindow.lab89 lab330 h 1443671237959903 42 673017156487031412822723845887512800619438226303796213588882795793577301006974008033608421649349888442368 336508578243518740888070639694122119444285356625555745045295886727608339928027261245297826131461579201439 [4657593925710058,4925011870077099,5240970280655904,5620004623446754,6083097426086475,6661698469612801,7405181848944656,8395737356111836,9781066178381257,11855896172990856,15305536502912250,22173452970429813,42529679967786895]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5255 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab89 FermatRank62Midwindow.lab1529) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5256 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5257 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5259 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab136 FermatRank66Midwindow.lab333) : False:=by
  exact _c.finish lab136 FermatRank66Midwindow.lab333 h 1443671237959903 42 1603368004169593109224653494050519651051763244311011672208233563008109217481544632296159501003036063808871593859350528 801684002084804094034761570077185718525495520605322406307478320215932777258905327031518869291953717988284549408598753 [4465955897635282,4706258797248812,4988075616465746,5323181149588689,5728268148283883,6227814273357178,6859219306135573,7682628898395675,8801327215149553,10408862459842336,12915220419100061,17366768775603554,27463981075833049]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5260 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab139 lab326) : False:=by
  exact _c.finish FermatRank60Midwindow.lab139 lab326 h 1443671237959903 43 1314486633763733228169382511499048438709840285749601979665786710534330666029246109440641448533886500864 657243316881873333944102211941561364642649161723949846667685789114214483070950225918437265976506159903 [4205662782147272,4406381001804467,4638558420537766,4910219974198945,5232373695832089,5620538856791404,6097320715070498,6696975909317960,7474029652699047,8520868325396175,10007505077915999,12284792034187081,16211962774721777,24600452992857812]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5258 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab139 FermatRank66Midwindow.lab333) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5259 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5260 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5254 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab139 FermatRank62Midwindow.lab1529) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n5255 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5258 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5246 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab139 FermatRank62Midwindow.lab1534) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5247 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5254 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5238 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab139 FermatRank60Midwindow.lab1027) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5239 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5246 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5264 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab166 FermatRank62Midwindow.lab1518) : False:=by
  exact _c.finish lab166 FermatRank62Midwindow.lab1518 h 1443671237959903 41 79192988076407075154049638300113360821831519942347491037600454845882351615403898974661341825397604194953325041100002787590144 39596494038203841394448777301528431830449528461806423921967368524726165887573382861984282650518593136743123445510915996851163 [5343525840012310,5730529309207443,6202803505515484,6792019902499054,7547750911887348,8552198187873844,9952326662624415,12039288670225464,15482718555784434,22241835928375438,41552081677242633,562079941463094816]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5265 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab169 lab327) : False:=by
  exact _c.finish FermatRank62Midwindow.lab169 lab327 h 1443671237959903 42 64924661115563226771645825385316952819706005529963757119755694849789552172122081542861639320195838122626383872 32462330557781889077517749449797044135155906656675018233084484350502167154875346976668366076676157934370827813 [4945444164482893,5256419418186475,5628009990272533,6079852366540184,6641091517739219,7356928887311436,8301445788175597,9605052535411650,11520592739367428,14611088955826288,20435792288053865,35501538408169067,166183704357551618]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5263 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab169 FermatRank62Midwindow.lab1518) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5264 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5265 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5268 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab193 FermatRank62Midwindow.lab1524) : False:=by
  exact _c.finish lab193 FermatRank62Midwindow.lab1524 h 1443671237959903 41 332159466660826500946931014120718669748451231420267851048971738161903730909895035085017964663632472865309511033185906092000491339776 166079733330414736427027185562695482703912900824974619486601142943780491585563902000448881063251643391835437123877104532359981406683 [4582423867173476,4845811455839119,5157452411214599,5531944108051614,5990432135239910,6564745909778493,7305121711794554,8295757275781260,9689347515237621,11794523446887704,15343153642441369,22594331693691623]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5269 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab339 lab329) : False:=by
  exact _c.finish FermatRank62Midwindow.lab339 lab329 h 1443671237959903 42 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907826982002829385634048909733202663503746056413298173970374583702735769541300682566123931368736914585399333 [4300168846799009,4518215088522596,4772300776811202,5072165933029262,5431407851883116,5869600384284324,6415982977742529,7116267030748144,8046136559714917,9340630691833124,11266520511011621,14434751090734613,20619739044206076]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5267 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab339 FermatRank62Midwindow.lab1524) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5268 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5269 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5271 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab59 FermatRank62Midwindow.lab1531) : False:=by
  exact _c.finish lab59 FermatRank62Midwindow.lab1531 h 1219767446077951 42 259698644462252907086583301541267811278824022119855028479022779399158208688488326171446557280783352490505535488 129849322231128026408173127646380654450784862440585404198167242352920030836010555159903941096099676128093169061 [3467349038009249,3630512341130254,3819219714391378,4039979177118937,4301714708945724,4617002029639409,5004149352406271,5490883854241149,6121302896123351,6970047235817194,8174283351202310,10016518010146898,13186468565454890]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5272 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab60 lab331) : False:=by
  exact _c.finish FermatRank62Midwindow.lab60 lab331 h 1219767446077951 43 507223914965337709153483010822788693903953168202841852498091366013980876344703762053606557189029985333018624 253611957482672232631915047386936485196950405687266630117403015631296520002956271310509309946415411962818597 [3228281840145438,3360013335155242,3510237311939291,3683141685417875,3884282184273042,4121190428569966,4404338058333129,4748726443509537,5176632962637797,5722630994498305,6443431390937823,7438977708124463,8903343749330609,11269681675646706]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n5272
