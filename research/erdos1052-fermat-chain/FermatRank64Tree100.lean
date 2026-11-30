import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets16
import FermatRank60Sets19
import FermatRank62Sets04
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets11
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank64Tree099

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3252 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab508 FermatRank62Midwindow.lab1618) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3253 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3254 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3256 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab716 lab716) : False:=by
  exact c.finish lab716 lab716 h 3000000000000001 35 958853855453755519536268978546539901225230714711883576353699823789191868443847303739975725907549525177610010624 479426927726879003006964873114718042381647907153796583240341481568618652629521916273246324227408718527157771957 [13496958155063474,15045289250049727,17129418554885758,20085654117058498,24606229707449600,32379567089192590]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3257 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab551) : False:=by
  exact c.finish FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab551 h 3000000000000001 36 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863439667547840431928325049456994241589217780493816349743232132522872132258155882691798738489941655143 [10956051290976220,11854272222596939,12981118893551882,14436608891150698,16389059560850968,19145390454521196,23330773143494194]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3255 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 lab716) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n3256 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3257 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3251 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab1618) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3252 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3255 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3260 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1379 FermatRank62Midwindow.lab1379) : False:=by
  exact c.finish FermatRank62Midwindow.lab1379 FermatRank62Midwindow.lab1379 h 3000000000000001 35 37426518989722403741231650130868256219848058176805697294448613608253318926071510548026599178028361735371243508144460859269185536 18713259494861254862136143001092487207910656717344728022518666260357065591815845515211576622283954468332297545697466319362066449 [12359790366279846,13608546681242197,15241814348096865,17469506604385855,20688321745583477,25748938512415057]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3261 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab649) : False:=by
  exact c.finish FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab649 h 3000000000000001 36 30683323374520176625160607313489276839207382870780274443318394361254139790203113719679223229041584805683520339968 15341661687260144334063927371044029326726599315470715455770909727873051801071278347812431619685665566734743164399 [9858714639745325,10547702053966379,11390571038507481,12445355254269172,13803466098435687,15617718731204155,18164296306099919]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3259 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab649 FermatRank62Midwindow.lab1379) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3260 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3261 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3264 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1406 FermatRank62Midwindow.lab1406) : False:=by
  exact c.finish FermatRank62Midwindow.lab1406 FermatRank62Midwindow.lab1406 h 3000000000000001 35 584789359214412558456744533294816503435125909012589020225759587628958108219867352312915612156693152115175679814757200926081024 292394679607207107232254766211737459505182708026182604298522084406699867403821046106650779298020923855859351718237914374687009 [12359620531438309,13608334739545513,15241540424035204,17469135513175712,20687784520669790,25748078585595092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3265 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab676) : False:=by
  exact c.finish FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab676 h 3000000000000001 36 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863439755229076488939085621502881168665335502255968976458767395010379436621066120692298094567916532959 [9858609585875126,10547578367790320,11390422552678420,12445172623950875,13803234413588387,15617412574637059,18163868364740743]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3263 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab676 FermatRank62Midwindow.lab1406) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3264 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3265 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3267 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab393 FermatRank62Midwindow.lab1815) : False:=by
  exact c.finish lab393 FermatRank62Midwindow.lab1815 h 2887375299825517 36 4568666868862598112943316666365753933086921164160851720513746778351235220467713689944653219974165250899809998552790632235008 2284333434431307854316737244742697031558839417099253988886038892022481019988651338511085061877728943757534721746149710236999 [9347289353463024,9985596130678565,10763876465880212,11733842238809754,12976255352439618,14624659896527966,16916923317578027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3268 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 lab806) : False:=by
  exact c.finish FermatRank60Midwindow.lab440 lab806 h 2887375299825517 37 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433124997160597052111383640541678262608255923758652872352169882336675628915791592562402319864587449 [7920855946886938,8323936088480452,8797193140410420,9360701464106897,10042998881428475,10886072487584583,11954339750238199,13351935772229956]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3266 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1815) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3267 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3268 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3262 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1819) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n3263 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3266 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3258 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1823) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n3259 c card cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3262 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3250 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank60Midwindow.lab1324) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3251 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3258 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3270 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab520 FermatRank62Midwindow.lab1580) : False:=by
  exact c.finish FermatRank62Midwindow.lab520 FermatRank62Midwindow.lab1580 h 1219767446077951 37 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670587791470376508190491055876130937791819883110754822233628675522771063186001881882540342887 [5410483254238504,5981310972399897,6732168722275018,7764169095617893,9271584412253622,11681245947817584,16149152346496549,27278257524168311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3271 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank62Midwindow.lab1822) : False:=by
  exact c.finish FermatRank58Midwindow.lab14 FermatRank62Midwindow.lab1822 h 980756872896511 38 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238971953389159864727353528761923696257799746544798357069053379800538702356308293972550841 [4620660330239705,5135813036786436,5820823970262008,6776286697776613,8201763324649879,10557198247998241,15193176637099682,28529673858188344,447980066711386655]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3269 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1318) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3270 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3271 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3249 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1324) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3250 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3269 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3241 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1325) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3242 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3249 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3235 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1326) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3236 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3241 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3207 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank58Midwindow.lab94) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n3208 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3235 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3274 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab266 FermatRank60Midwindow.lab621) : False:=by
  exact c.finish FermatRank60Midwindow.lab266 FermatRank60Midwindow.lab621 h 1219767446077951 37 13626132832964622132525803672060361310872603933033297726548480338084230374474931632846274367062016 6813066416482354281410131330278672948344078012367211940422925412457823939967086968872141279785743 [5833219914099949,6518017170070533,7441546132680233,8754999751651013,10771406164259774,14261276280803522,21769509429896525,49653942220556648]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3276 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab391 FermatRank60Midwindow.lab657) : False:=by
  exact c.finish FermatRank60Midwindow.lab391 FermatRank60Midwindow.lab657 h 1219767446077951 37 218018125327433954120412858752965780973961662928532763624775685409347685991598906125540389872992256 109009062663717827980233740611129236076510654318987766604373541334016769994174806228038579958543983 [4739969902109633,5153068807184581,5676013234029524,6359334348030464,7290170472369827,8632748728082351,10737841019394890,14512679442442517]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3277 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab196 FermatRank60Midwindow.lab1578) : False:=by
  exact c.finish FermatRank60Midwindow.lab196 FermatRank60Midwindow.lab1578 h 721835618979967 38 425816651030144441641431364751886290964768872907290553954640010565132199202341613526446073970688 212908325515074751110190479683227939055030077774239334814569750544583589516052216584309648116913 [3197466712863335,3524127918164250,3950099535970793,4528787763617657,5360256137281024,6656415102199763,8957898178057135,14175254522635914,37427361712182099]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3275 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab196 FermatRank60Midwindow.lab1579) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3276 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3277 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3273 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab196 FermatRank60Midwindow.lab1580) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n3274 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3275 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3280 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab328 FermatRank60Midwindow.lab635) : False:=by
  exact c.finish FermatRank60Midwindow.lab328 FermatRank60Midwindow.lab635 h 1219767446077951 37 851633302060288883282862729503772581929537745814581107909280021130264398404683227052892147941376 425816651030147639354340616798702485828101099664670445017851943018993042065059859874247347864441 [4927026451477361,5381349292803795,5962578555738259,6732519655389991,7800889495694951,9382902862098344,11966201237520642,16941480041010847]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3282 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab361 FermatRank62Midwindow.lab918) : False:=by
  exact c.finish FermatRank62Midwindow.lab361 FermatRank62Midwindow.lab918 h 1219767446077951 37 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682354640406890916796503683514636472308234781266924808201453179544809744828027274592056905081 [4212206935779565,4520247608485833,4898984971594864,5375911668993831,5994898589464772,6830525469628355,8020649888667864,9851585675267361]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3283 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab234 FermatRank62Midwindow.lab1187) : False:=by
  exact c.finish FermatRank60Midwindow.lab234 FermatRank62Midwindow.lab1187 h 828652498124287 38 6653385172346006900647365074248223296324513639176414905541250165080190612536587711350719905792 3326692586173044490779842066844128642107175827244694634840894381078482628733550575034822167929 [3080236676297807,3324367761858608,3627877556846215,4015428922723693,4527537820276489,5235749986965188,6279381269667700,7970657682413468,11183653553907763]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n3283
