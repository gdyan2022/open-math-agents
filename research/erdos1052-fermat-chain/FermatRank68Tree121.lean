import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets04
import FermatRank60Sets19
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets18
import FermatRank62Sets24
import FermatRank62Sets25
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank68Tree120

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab452 FermatRank66Midwindow.lab317) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n3928 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3929 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3923 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab452 FermatRank62Midwindow.lab1466) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3924 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3927 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab272 FermatRank62Midwindow.lab1475) : False:=by
  exact _c.finish lab272 FermatRank62Midwindow.lab1475 h 1334745081479167 39 557698592390453871208900960249725821910024556171978969789275729779203518123500206292071926266377594103980712713963700224 278849296195228871993214654128863917446300109807253174578820133074183073827486316748776260812838578979112140082834100019 [5616187592501795,6133973318240039,6794227963475162,7665132030319115,8866628171179872,10631050305418166,13475041245351277,18826127813428551,32612401734328977,148992881825542430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab99 lab335) : False:=by
  exact _c.finish FermatRank66Midwindow.lab99 lab335 h 1334745081479167 40 457217147566678771751532067559499693501105649333898342301225578207584318372653629178989279702925455654912 228608573783341160802080815086108566164769461281509910293560297277264567277545023500261826700669030091469 [5151956379924620,5559646759467845,6064835555665816,6707247695661813,7551580497644513,8710785713900745,10401368939335984,13097349422205955,18075143636026084,30357028832990133,110304833987266536]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab99 FermatRank62Midwindow.lab1475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3932 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3935 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab190 FermatRank66Midwindow.lab323) : False:=by
  exact _c.finish lab190 FermatRank66Midwindow.lab323 h 1334745081479167 40 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631307047856530756550906446212384907011445183210879800295871581037254738317194064573178307629907929191952563 [4907378769355927,5268999849470363,5712071749969004,6267605653440566,6984643823041471,7945593470686015,9300415692680319,11353690774236028,14833101350076045,22015006901117014,45528795546159721]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3936 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 lab331) : False:=by
  exact _c.finish FermatRank62Midwindow.lab277 lab331 h 1334745081479167 41 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670588743519506662915823859699427919741362795346417885164499594679949205999958572444370299213 [4570374044808924,4865225566945569,5219202556306300,5652071137727612,6193513025280299,6890234738430961,7820217265457654,9124155545348557,11084368615383579,14362922794951222,20963622641573666,41121502883920090]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank66Midwindow.lab323) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3935 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3936 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3930 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3931 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3934 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3922 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1476) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3923 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3930 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3940 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab244 FermatRank64Midwindow.lab788) : False:=by
  exact _c.finish lab244 FermatRank64Midwindow.lab788 h 1334745081479167 39 146197339803603139614186133323704125858781477253147255056439896907239527054966838078228903039173288028793919953689300231520256 73098669901802102796185495065000047380658401717512476213891370728247381882331090610579261601936266230468571902436861276681139 [5348792623843871,5808480582873852,6387072110731216,7137553642338199,8149886758150840,9590076502862665,11802048591688154,15633259336531801,23888210463068977,54694168885282909]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3941 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 lab414) : False:=by
  exact _c.finish FermatRank64Midwindow.lab197 lab414 h 1334745081479167 40 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965860206061591125741761235311704139104996106664841930219554563009535010060780879401079159395991168589 [4931456739342280,5297483011769540,5746448485092662,6310145346805249,7038994813350805,8018033937364392,9402776716049064,11511307694432645,15111877399983117,22655304826664446,48455386467520735]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3939 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab197 FermatRank64Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3940 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3941 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3943 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab124 lab342) : False:=by
  exact _c.finish lab124 lab342 h 1219767446077951 40 7670830843630044156290151828372319209801845717695068610829598590313534947550778429919805807260396201420880084992 3835415421815054590692366979387294346000609453449115952560704503427960129245411727368910999005365471096176919077 [4718689541583926,5093311160501756,5557771358270923,6148789485323951,6926252102180254,7994905598949882,9556039419786451,12052016655150228,16681414424430388,28220964375892893,107663583613680743]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3945 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab142 lab343) : False:=by
  exact _c.finish lab142 lab343 h 1219767446077951 40 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965860227981900139994557151226688756388089134021416324811931560500794845756044750813119229292654371957 [4718667881535805,5093285277645728,5557739728657993,6148749724689170,6926200249712427,7994834537613838,9555934911484513,12051845386479293,16681076059340732,28219964732232352,107648551004809400]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3946 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 lab474) : False:=by
  exact _c.finish FermatRank62Midwindow.lab406 lab474 h 1219767446077951 41 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108283508466954089278475465101828290192260603237460363291703280338381159918107267894493294313054227 [4317357132308186,4610035863614721,4963793781487828,5399978329844695,5951196771884118,6669867627078609,7645961300959346,9047963546351449,11232424124889930,15107916468050049,23877995327214702,62704044796120576]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3944 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 lab475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n3945 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3946 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3942 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 FermatRank64Midwindow.lab875) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3943 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3944 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3938 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 FermatRank62Midwindow.lab1999) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3939 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3942 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3949 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab104 FermatRank66Midwindow.lab394) : False:=by
  exact _c.finish lab104 FermatRank66Midwindow.lab394 h 1219767446077951 40 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445835444116650101859019065152033551206216836857456789630603278670902138820364060444637282699213 [3825139300230573,4046773604217441,4309621979527160,4626358823686649,5015449054675392,5504881390269766,6139217507367456,6993990105955917,8208267832320078,10069250910719236,13281085799132053]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3950 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab50 lab415) : False:=by
  exact _c.finish FermatRank66Midwindow.lab50 lab415 h 1219767446077951 41 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647486497317872931451406885268289696760864243743719288079018466222940463361840913123649101 [3515115084933359,3688646654758313,3890562594148036,4128447397375938,4412851941643003,4758900888462520,5189072335015250,5738285103833973,6463887662658161,7467112609349921,8944982756931616,11338718976115763]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3948 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab50 FermatRank66Midwindow.lab394) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3949 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3950 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3952 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab92 lab344) : False:=by
  exact _c.finish lab92 lab344 h 980756872896511 41 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670590025724764875270434951014634302581568139604245199414552414823922577829006122763041869459 [3462109020059030,3695876733597329,3978272069818355,4326229392295463,4765578791490888,5337770390819847,6113784524213353,7226128196130664,8953943489689467,12003422828606105,18830268982265823,47872477379542059]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3953 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 lab476) : False:=by
  exact _c.finish FermatRank60Midwindow.lab332 lab476 h 980756872896511 42 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309747196392006730905079299017337211871355510832266693873034444259946743738973210050535443 [3218570613604541,3408245387426700,3633051097582918,3903744129525539,4235971156131534,4653404676127679,5193645952010853,5920236371033492,6949688758285560,8521220362670801,11216011814130001,16908076258658985,36863067896829906]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3951 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank66Midwindow.lab449) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3952 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3953 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3947 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank62Midwindow.lab2001) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3948 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3951 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank62Midwindow.lab2002) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3938 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3947 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank60Midwindow.lab1550) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3922 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3937 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3956 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab409 FermatRank62Midwindow.lab1465) : False:=by
  exact _c.finish FermatRank62Midwindow.lab409 FermatRank62Midwindow.lab1465 h 1219767446077951 41 14982091491464929992754202789789685956644229917373180880526559746706122944435114120937120717305461330900156416 7491045745732541743657274831574310321973690648916310106705347438618882056407193033747577282800624136659465133 [4001873094146953,4243863409583719,4531961326524156,4880732100924865,5311597836944736,5857410692010335,6571249604334308,7544819099237698,8951397488695194,11162478682016512,15144717119633478,24448084773207798]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3958 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab94 FermatRank62Midwindow.lab1474) : False:=by
  exact _c.finish lab94 FermatRank62Midwindow.lab1474 h 1219767446077951 41 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729445759979196800953869768566438787326709960537521563527415544148780683423403640935981327661 [3256256828675776,3398090744315890,3561160034911125,3750619640012011,3973439895501488,4239282836621438,4561940337667961,4961804623237348,5470353257244382,6138866406170210,7056905386884824,8396230513998387]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3959 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 lab339) : False:=by
  exact _c.finish FermatRank60Midwindow.lab362 lab339 h 1219767446077951 42 27906320041911546127412845920379619964667092854852193743971287732396503806924659984069169903743008768 13953160020955965588332574094155809537746119748347187010746345712002677548540361639873406573573370797 [3043936417879904,3159169477691351,3289942802038573,3439627318375745,3612644884752862,3814912460462373,4054532348763065,4342903736449968,4696589504452929,5140613497657935,5714654262375665,6485612846514351,7575791942651210]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3957 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank62Midwindow.lab1474) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3958 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3959 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n3957
