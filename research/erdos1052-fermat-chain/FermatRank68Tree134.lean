import BinaryChildSieveClash01
import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets19
import BinaryChildSieveSets20
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank64NineGate
import FermatRank68Extra0572
import FermatRank68Tree132
import FermatRank68Tree133

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4287 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1255) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n4288 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4289 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4285 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1258) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n4286 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4287 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4283 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1261) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n4284 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4285 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4281 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1264) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:61299643920583∈X
  · exact n4282 _c _card _cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4283 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4279 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1268) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:61298357828293∈X
  · exact n4280 _c _card _cover (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4281 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4277 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1269) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791489393023∈X
  · exact n4278 _c _card _cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4279 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4275 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1312) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:45114726186247∈X
  · exact n4276 _c _card _cover (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4277 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4273 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1313) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649354287367∈X
  · exact n4274 _c _card _cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4275 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4271 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s364 FermatWindowSuccessorSieve.s1314) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649237372927∈X
  · exact n4272 _c _card _cover (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4273 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4342 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s408 FermatWindowSuccessorSieve.s793) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4344 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s444 FermatWindowSuccessorSieve.s803) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4346 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s497 FermatWindowSuccessorSieve.s800) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4348 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab53 FermatRank60Midwindow.lab677) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4350 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab81 FermatRank60Midwindow.lab691) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4353 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab320 FermatRank60Midwindow.lab631) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4355 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab447 FermatRank60Midwindow.lab688) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4358 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab786 FermatRank60Midwindow.lab786) : False:=by
  exact _c.completeState row4358 (by simpa only [same4358] using h) (close4358)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4359 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab600 FermatRank62Midwindow.lab600) : False:=by
  exact _c.completeState row4359 (by simpa only [same4359] using h) (close4359)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4357 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab600 FermatRank60Midwindow.lab786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4358 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4359 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4361 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab742 FermatRank62Midwindow.lab742) : False:=by
  exact _c.completeState row4361 (by simpa only [same4361] using h) (close4361)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4362 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab157 FermatRank60Midwindow.lab157) : False:=by
  exact _c.completeState row4362 (by simpa only [same4362] using h) (close4362)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4360 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab157 FermatRank62Midwindow.lab742) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4361 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4362 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4356 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab157 FermatRank60Midwindow.lab786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4357 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4360 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4354 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab157 FermatRank60Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4355 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4356 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4352 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab157 FermatRank60Midwindow.lab818) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4353 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4354 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4365 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab624 FermatRank60Midwindow.lab624) : False:=by
  exact _c.finish FermatRank60Midwindow.lab624 FermatRank60Midwindow.lab624 h 3000000000000001 40 420313302085033816024587565544379423405313423916665843799355179141197782707482036088644436230939885911112835100665584812032 210156651042517700289504499528632054554574319752456898916199128141652730121443390131412404139213632294961970786963326701823 [10610258540815198,11348415607496116,12245148870160699,13357707367224012,14774667377852396,16640756659590057,19209729679768782,22970854315864943,29004692798793228,40263065324658743,68712296259297808]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4366 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab285 FermatRank60Midwindow.lab285) : False:=by
  exact _c.finish FermatRank60Midwindow.lab285 FermatRank60Midwindow.lab285 h 3000000000000001 41 344584784121360083365234609094406553917152371867543661357507991446311578115570692113207511884467142882492416 172292392060680832464176427903468607427543232150559030763664847909536922960351802543293995058104971007881473 [8932919581886687,9397543497187479,9941122683319199,10585651692816800,11362130663072098,12315700042343169,13514740715230076,15068040072581994,17159810597059011,20128763500374620,24673052554561724,32499252680412353]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4364 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab285 FermatRank60Midwindow.lab624) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4365 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4366 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4369 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab667 FermatRank60Midwindow.lab667) : False:=by
  exact _c.finish FermatRank60Midwindow.lab667 FermatRank60Midwindow.lab667 h 3000000000000001 40 1762921764188465674687191724513052793106599715187367215311010625292642424801122733894745713461176087236524208714062065039445065728 881460882094237283723048523882937481169701832772987991029617326759477915479255428786050855223022165143423167907149539882193663743 [7929695532994514,8278503228600605,8680430237681700,9148610828520528,9700898313882707,10362193605900868,11168303536120326,12172645597515529,13458592460903690,15163893325555302,17533641617098689]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4370 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab408 FermatRank60Midwindow.lab408) : False:=by
  exact _c.finish FermatRank60Midwindow.lab408 FermatRank60Midwindow.lab408 h 3000000000000001 41 1445293338379357083099136981863105786720927861933525849006441198555230437336450616213194719927068075260609470398464 722646669189682779264010265737595867061031974237254309872645278033264828918285791099102311606581473606058621979393 [6991625755785520,7232194194257525,7503619625141635,7812245796049700,8166283295680219,8576550806477021,9057600012721679,9629477701413702,10320590040168544,11172566938649745,12248970501594082,13651929294167441]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab408 FermatRank60Midwindow.lab667) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4369 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4370 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab776 FermatRank60Midwindow.lab776) : False:=by
  exact _c.finish FermatRank60Midwindow.lab776 FermatRank60Midwindow.lab776 h 3000000000000001 40 1681253208340135264098350262177517693621253695666663375197420716564791130829928144354577744923759543644451340402662339248128 840626604170073844508298385458098654656402405511698344082764264093751420771501981627024231893521666405260956217071642972031 [5412520790831153,5526475814790184,5651729838910672,5790051019608979,5943596743253980,6115026966722106,6307659611695995,6525687416818867,6774486606224853,7061066172838241,7394738650511247]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4373
