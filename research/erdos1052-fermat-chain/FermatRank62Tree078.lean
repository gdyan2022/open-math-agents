import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Sets24
import FermatRank62Sets25
import FermatRank62Tree077

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2551 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab407 lab1464) : False:=by
  exact c.finish lab407 lab1464 h 1219767446077951 34 29964182982929859985508405579579371913288459834746361761053119493412245888870228241874241434610922661800312832 14982091491464989248763533171027590661928623246539088754045735343551048097050418708642581683207803141937962797 [8596446444270403,10525327919364460,13820113222266341,20726948513563856,44391239110409045]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2552 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab348 lab1473) : False:=by
  exact c.finish FermatRank60Midwindow.lab348 lab1473 h 828652498124287 35 55812640083823092254825691840759239929334185709704387487942575464793007613849319968138339807486017536 27906320041911755643685226764563794179603917357110735203846116676267711817268053064420412748272246573 [4661791613452797,5395913553509087,6477845778175804,8231495017578890,11564017771320241,20353462115229491]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2550 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab348 FermatRank60Midwindow.lab939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2551 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2552 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2554 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab360 lab1463) : False:=by
  exact c.finish lab360 lab1463 h 1219767446077951 35 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108283174027195543836966505894887518166786743014898878062340807581673605660394706273561444038634893 [3985322092830485,4270070521754629,4620186142353860,5061096161362049,5633380449589329,6406034793262243]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2555 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab233 lab1472) : False:=by
  exact c.finish FermatRank60Midwindow.lab233 lab1472 h 828652498124287 36 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309746573449412766263729666392584056243922056427342053081434429304644311675140886057610637 [2918537151334324,3145171740708373,3426939280938197,3786743808811580,4262215367765923,4919811638502381,5888962706372960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2553 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2554 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2555 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2549 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2550 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2553 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2539 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab233 FermatRank60Midwindow.lab943) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2540 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2549 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2559 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab278 lab1461) : False:=by
  exact c.finish lab278 lab1461 h 1219767446077951 34 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445835083290590256526432204040189140100826596880535829374096722920444528396277734882030835193677 [8205216404119535,9928165053306214,12779304438268892,18406143812548786,34706482287258096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2560 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab354 lab1764) : False:=by
  exact c.finish FermatRank60Midwindow.lab354 lab1764 h 721835618979967 35 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647102310234290602884500191976813222967623444654788967307188228103028233240410103636259347 [4256790503982350,4973086769063180,6053442970840447,7869975893541356,11564017771320229,23159366344643905]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2558 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab354 FermatRank60Midwindow.lab1180) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2559 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2560 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2562 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab252 lab1460) : False:=by
  exact c.finish lab252 lab1460 h 1219767446077951 35 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682354974059488348798038906071928803961390148410924810118387365509281813712015516683806941613 [3901543333053195,4171277265805873,4501338834527618,4914515253298564,5446723224441468,6158056417228592]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2563 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab280 lab1763) : False:=by
  exact c.finish FermatRank60Midwindow.lab280 lab1763 h 721835618979967 36 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238988785531819300836612882918267842808762127668038790972480485832459201986519405219281843 [2758777006071054,3000710669677545,3307860651654449,3710704615439500,4262215367765922,5063311186763442,6332963407845853]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2561 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab280 FermatRank60Midwindow.lab1179) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2562 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2563 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2557 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab280 FermatRank60Midwindow.lab1180) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2558 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2561 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2567 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab452 lab1466) : False:=by
  exact c.finish lab452 lab1466 h 1219767446077951 34 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863440178675325206900599688278812668911710222689053901277031359293590095582492717340012627014200551757 [6275263805012282,7176611281275846,8469098938554962,10477880240872245,14026653404393910]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2568 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab277 lab1475) : False:=by
  exact c.finish lab277 lab1475 h 828652498124287 35 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670588743519506662915823859699427919741362795346417885164499594679949205999958572444370299213 [3901538818739325,4379162922935927,5032587979704042,5980767419288813,7481226721403089,10214758553991543]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2566 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab277 lab1476) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2567 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2568 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2570 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab406 lab1999) : False:=by
  exact c.finish lab406 lab1999 h 721835618979967 35 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108283508466954089278475465101828290192260603237460363291703280338381159918107267894493294313054227 [3685548771482598,4191738228440938,4906452849816083,5991971200168219,7837936463893580,11674216133127533]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2571 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab332 lab2001) : False:=by
  exact c.finish FermatRank60Midwindow.lab332 lab2001 h 721835618979967 36 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309747196392006730905079299017337211871355510832266693873034444259946743738973210050535443 [2758774811661035,3000707999333356,3307857311223606,3710700284463765,4262209475156837,5063302602673933,6332949531370154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2569 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab332 lab2002) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2570 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2571 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2565 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank60Midwindow.lab1550) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2566 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2569 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2574 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab409 lab1465) : False:=by
  exact c.finish lab409 lab1465 h 1219767446077951 35 14982091491464929992754202789789685956644229917373180880526559746706122944435114120937120717305461330900156416 7491045745732541743657274831574310321973690648916310106705347438618882056407193033747577282800624136659465133 [3416233129149838,3607283898146161,3834736507058902,4110090190252518,4450257647169914,4881175576675279]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2575 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab362 lab1474) : False:=by
  exact c.finish FermatRank60Midwindow.lab362 lab1474 h 828652498124287 36 27906320041911546127412845920379619964667092854852193743971287732396503806924659984069169903743008768 13953160020955965588332574094155809537746119748347187010746345712002677548540361639873406573573370797 [2609088358182775,2779731439113467,2986551923057852,3242418707917368,3567125333077203,3992771532386333,4575087223644546]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2573 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank60Midwindow.lab946) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2574 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2577 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab282 lab1998) : False:=by
  exact c.finish lab282 lab1998 h 721835618979967 36 29261897444267441392098052323807980384070761557369493907278437005285396375849832267455313900987229161914368 14630948722133930264696538172917294007098390899907963266646714214410268542054743319814978267739808400304563 [2513325157412364,2705147349498242,2942973797982389,3245609065172437,3643723056302153,4190962298474074,4990424828949927]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2578 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 lab2000) : False:=by
  exact c.finish FermatRank56Midwindow.set348 lab2000 h 721835618979967 37 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929731436758005024984922021298284555099374298877604241243875237827189299690257440991667 [2069770917312451,2183006595328821,2317012213766075,2478079276605418,2675325722056461,2922483944051103,3241242758376966,3667985788705172]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2576 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1546) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2577 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2578 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2572 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1548) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2573 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2576 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2564 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1550) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2565 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2572 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2556 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1552) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2557 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2564 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2538 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1554) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2539 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2556 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2538
