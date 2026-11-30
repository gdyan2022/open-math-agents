import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank62Extra069
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets10
import FermatRank62Sets17
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Tree075

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2492 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1405 lab1405) : False:=by
  exact c.finish lab1405 lab1405 h 3000000000000001 33 9137333737725196225886633332731507866173842328321703441027493556702470440935427379889306439948330501799619997105581264470016 4568666868862605220196134279592270140936960280556112931786514120508741763752780661483268593910388116944271752756879250513397 [21212979268000283,26179766117334804,34871241666187278,53990689633074109]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2490 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1405 lab1482) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2491 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2492 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2494 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1454 lab1454) : False:=by
  exact c.finish lab1454 lab1454 h 3000000000000001 33 245466586996161413001284858507914214713659062966242195546547154890033118321624909757433785832332678445468162719744 122733293498080906098487690851187835804918147888690357027565173134658705821212711355195280696508816259502677188049 [20291795636011963,24749800821887844,32304912870231710]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2495 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab674 lab674) : False:=by
  exact c.finish lab674 lab674 h 3000000000000001 34 7491045745732464996377101394894842978322114958686590440263279873353061472217557060468560358652730665450078208 3745522872866241395602336723260666846016210240162700101569681902210139398812581595333401811391311809402484747 [14312898190422852,16159468058700284,18726448240753384,22537590763474482,28786741621392810]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2493 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab674 lab1454) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2494 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2495 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2489 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab674 lab1482) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2490 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2493 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2498 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1459 lab1459) : False:=by
  exact c.finish lab1459 lab1459 h 3000000000000001 33 2339157436857650233826978133179266013740503636050356080903038350515832432879469409251662448626772608460702719259028803704324096 1169578718428827252595111809484475267525974403177374370051505114008346085586661936866763769852177274564381175941322709731712489 [18072027823408260,21437762795556774,26738896453981023,36318451581280301]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2499 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab838 lab838) : False:=by
  exact c.finish lab838 lab838 h 3000000000000001 34 71385419825978095514739322911964905204483143190013308133027293411738050319808026405385206562096332045309531227387353628672 35692709912989139674418969117291577528437690430856719471231017128573307847226740175211951434473058660767965417564501394067 [13202688143085124,14719658724259479,16766510625600139,19679626638841598,24156538166703082]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2497 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab838 lab1459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2498 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2499 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2501 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1440 lab1440) : False:=by
  exact c.finish lab1440 lab1440 h 3000000000000001 34 1917707710907511039072537957093079802450461429423767152707399647578383736887694607479951451815099050355220021248 958853855453758056524354819697610855057797582355517291538956341039776281950609080210222171678379294982332092439 [12850289391334977,14270137738602049,16168245602470706,18835197251738103,22856768842362435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2502 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 FermatRank60Midwindow.lab342) : False:=by
  exact c.finish FermatRank60Midwindow.lab342 FermatRank60Midwindow.lab342 h 3000000000000001 35 58523794888534882784196104647615960768141523114738987814556874010570792751699664534910627801974458323828736 29261897444267540738040708498479280008816313396586154690386555688011848649378144300093311154113621887063917 [10309091475369967,11104839386077108,12095023451152091,13360825782605808,15035929503767982,17357144729949922]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2500 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 lab1440) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2501 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2502 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2496 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 lab1459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2497 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2488 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 lab1482) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n2489 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2496 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2480 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 lab1486) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n2481 c (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2488 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2464 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 FermatRank60Midwindow.lab1178) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n2465 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2480 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2462 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 FermatRank60Midwindow.lab1183) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2463 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2464 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2460 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab342 FermatRank60Midwindow.lab1185) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2461 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2462 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2506 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab713 FermatRank60Midwindow.lab933) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2508 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab921 FermatRank60Midwindow.lab921) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2509 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab466) : False:=by
  exact c.completeState row2509 (by simpa only [same2509] using h) (close2509)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2507 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab921) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2508 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2509 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2505 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2506 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2507 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2510 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab928) : False:=by
  exact c.finish FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab928 h 1219767446077951 35 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108281002320276923668448767352100559986060346236484385012904665423066783531380673510323839970194643 [8446529921412240,10228993815046905,13178615418507030,18999799752632522,35863031696012172,673076348561792585]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2504 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2505 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2510 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2513 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab550 lab1762) : False:=by
  exact c.finish lab550 lab1762 h 1219767446077951 34 125678892542034643456657847556052077933393440238716004119832143303696956580671953795806098346154331364079699312508928 62839446271017528098578669496327331523640582047962575201235840233266660560401805876331016240943225962688959113959379 [10352951434846650,13391448161271644,19459620393292672,37593873745374778,6283993381799839971]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2515 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab648 lab1480) : False:=by
  exact c.finish lab648 lab1480 h 1219767446077951 34 8043449122690217181226102243587332987737180175277824263669257171436605221163005042931590294153877207301100756000571392 4021724561345123269199579764525106768268225232953173904704445680799271210363560991197991148142671569949179213567095547 [9315517868080302,11660795840359733,15919074462707201,26043007525042940,80969407740681048]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2517 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab675 lab1483) : False:=by
  exact c.finish lab675 lab1483 h 1219767446077951 34 125678892542034643456657847556052077933393440238716004119832143303696956580671953795806098346154331364079699312508928 62839446271017551083688614425356110290847760074663038258776086479982412408227099225705817312728814958997128184685227 [9315418554405470,11660635510259175,15918766317202761,26042156220452531,80960905103346016]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2518 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab439 lab1462) : False:=by
  exact c.finish FermatRank60Midwindow.lab439 lab1462 h 1219767446077951 35 981866347984645652005139434031656858854636251864968782186188619560132473286499639029735143329330713781872650878976 490933173992325118387836204479532927050474369880426125823669022942115776254000940488909018251341869672793470197197 [7495538093411204,8832049256666413,10891851874952040,14479904011823143,22300056676440431,52603653707590293]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2516 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab439 lab1483) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n2517 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2518 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2514 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab439 lab1487) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n2515 c (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2516 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2512 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab439 FermatRank60Midwindow.lab1182) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n2513 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2514 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2512
