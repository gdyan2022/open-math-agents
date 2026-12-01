import BinaryChildSieveSets12
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets13
import FermatRank60Sets18
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Sets09
import FermatRank64Sets11
import FermatRank68Tree099

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3248 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1667) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3249 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3250 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3244 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1673) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3245 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3248 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3240 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1677) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3241 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3244 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3210 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank60Midwindow.lab1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n3211 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3240 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3254 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab207 FermatRank62Midwindow.lab832) : False:=by
  exact _c.finish FermatRank62Midwindow.lab207 FermatRank62Midwindow.lab832 h 1219767446077951 39 69711260339389934127947825905454230939574914386695328143090876578897954139916592000620309443126253122660634428685942784 34855630169695327862115042272330960361824994963005006438616509134167732908737176046827575732162136235637841927223981177 [3767673448547185,3986827878232293,4247230730129465,4561737218526702,4949163652720647,5438195800372090,6074836326022290,6937794645070998,8173837350965096,10091632335630534]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3256 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab93 FermatRank64Midwindow.lab411) : False:=by
  exact _c.finish FermatRank64Midwindow.lab93 FermatRank64Midwindow.lab411 h 1219767446077951 39 292390218086544558272588077986550302646782821711773761611878635998378004640868721494569766378542215977387989626775164562702336 146195109043273978743470632306734639164302660461184159135331122872034993920203281727883734096274079037853449231483740253339257 [3354662966366128,3516636270652848,3705204998812620,3927505324575841,4193477270641614,4517391769803421,4920497745953234,5435881074322144,6118040567131944,7063554679609622]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3257 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank64Midwindow.lab583) : False:=by
  exact _c.finish FermatRank62Midwindow.lab121 FermatRank64Midwindow.lab583 h 828652498124287 40 544619221401483860374592389886361179215429018646057251117897473272640266718098375004846167524423852520786206474108928 272309610700746063392283325197336328690037635289698846400428459666902879416974673487202211139213254415057970627886713 [2635336128245743,2791386585536494,2976942987117570,3201247543643677,3477852414043553,3827463594527463,4283378981181713,4902776369076681,5792797103507111,7180375155494376,9644613083154218]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3255 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1251) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3256 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3257 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3253 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1270) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3254 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3255 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3260 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab272 FermatRank62Midwindow.lab884) : False:=by
  exact _c.finish FermatRank62Midwindow.lab272 FermatRank62Midwindow.lab884 h 1219767446077951 39 1115380165430238946047165214487267695033198630187125250289454025262367266238665472009924951090020049962570150858975084544 557690082715126061681196410441319497155953496977210994109111928671866629567091355475920023226164560918277596714706048537 [3301114506287893,3456316529039333,3636529822902446,3848330206244981,4100820091281108,4406970907943371,4785923197270776,5267148986198785,5898509956646035,6763251649998117]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3261 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab177 FermatRank62Midwindow.lab1660) : False:=by
  exact _c.finish FermatRank62Midwindow.lab177 FermatRank62Midwindow.lab1660 h 721835618979967 40 2178476885605935441498369559545444716861716074584229004471589893090561066872393500019384670097695410083144825896435712 1089238442802985031627334084524583139622513771204941076630287807026776129789814095628473165723836818245243597748964807 [2516887782141153,2688304264575817,2895915579138246,3152538780195205,3477852414043552,3903697525788982,4485191305395011,5326752121035830,6653100293589474,9052599486975130,14712562269841976]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3259 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab177 FermatRank62Midwindow.lab1664) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3260 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3261 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3264 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab103 FermatRank64Midwindow.lab426) : False:=by
  exact _c.finish FermatRank64Midwindow.lab103 FermatRank64Midwindow.lab426 h 1219767446077951 39 4678243489384712932361409247784804842348525147388380185790058175974048074253899543913116262056675455638207834028402633003237376 2339121744692387081975129821803674052759991326457875529291123966697285878466791619112239810027233498798346791634302908474581017 [2979695603388327,3097298316497396,3231743486964043,3386928319126379,3568052882175103,3782214210135337,4039358112744176,4353868002056693,4747350570709208,5253821182605528]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3265 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab40 FermatRank64Midwindow.lab592) : False:=by
  exact _c.finish FermatRank64Midwindow.lab40 FermatRank64Midwindow.lab592 h 828652498124287 40 8713907542423741765993478238181778867446864298336916017886359572362244267489574000077538680390781640332579303585742848 4356953771211943388396499875719588388496559932581847903281110393412420785634436631094875912957210958718925245777174553 [2403657540314747,2526802367206711,2670837150625426,2841570109778813,3047182621188822,3299579159095092,3616777003309288,4027407661897630,4579883093724035,5363043966010063,6559497657573293]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3263 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab40 FermatRank64Midwindow.lab605) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3264 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3265 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3267 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab82 FermatRank64Midwindow.lab884) : False:=by
  exact _c.finish FermatRank64Midwindow.lab82 FermatRank64Midwindow.lab884 h 721835618979967 40 9137194315204517446018377437079696957711963178492930050371207374949312645027147546705305199329444249293374675836723892584448 4568597157602337152284968298956554245729791026414618552174809201888450824792621149771352550544329708439733453325213178758087 [2330046841407556,2471219810829125,2639562906529906,2843755036059297,3096611968953346,3417884622620320,3839684115542441,4417943848548925,5259540956184930,6597395153967898,9053960052054773]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3268 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank64Midwindow.lab889) : False:=by
  exact _c.finish FermatRank62Midwindow.lab65 FermatRank64Midwindow.lab889 h 721835618979967 41 17019350668796370636706012183948786850482156832689289097434296039770008334940574218901442735138245391274568952315904 8509675334398361636760721205724391366039164106741555073768529687766368696747114633160920275509579450415040197002183 [1978787655989170,2068851336460779,2172817746348869,2294175283554267,2437685918627310,2610024778706753,2820848203178926,3084667244971762,3424337127784057,3878061786175886,4514878035531971,5473622790902405]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3266 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank64Midwindow.lab891) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3267 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3268 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3262 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank62Midwindow.lab1933) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3263 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3266 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3258 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank62Midwindow.lab1936) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3259 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3262 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3252 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank60Midwindow.lab1440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3253 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3258 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3271 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab194 FermatRank62Midwindow.lab821) : False:=by
  exact _c.finish FermatRank62Midwindow.lab194 FermatRank62Midwindow.lab821 h 1219767446077951 40 5645590958162799842430673777514306138525680648412081989496756745504661366222612535675692331069921224143858040832 2822795479081447654244628768121936216635868365043016317475265446209448158834949282042118613818604705718380378537 [2365486139017520,2423863507431810,2488509224277475,2560490177321245,2641129932511910,2732090865340546,2835489984637972,2954065757318050,3091424209408204,3252412035206454,3443700382030869]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3273 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab87 FermatRank64Midwindow.lab405) : False:=by
  exact _c.finish FermatRank64Midwindow.lab87 FermatRank64Midwindow.lab405 h 1219767446077951 40 23679324738186064030306344747723364294042816446357389136874204804697183186992968648834699046975894870111480356093820928 11839662369093247310377091490702351902350868918759053145672317947994358642031305345570491385096905640395870610312111017 [2199707388500402,2245973439309794,2296824704457351,2352978350559551,2415309331980483,2484896311317210,2563084607926898,2651574026409577,2752543846644286,2868834711358542,3004220109513062]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3274 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab88 FermatRank64Midwindow.lab578) : False:=by
  exact _c.finish FermatRank62Midwindow.lab88 FermatRank64Midwindow.lab578 h 828652498124287 41 44106179360646873768989638886830516707231880065719390542943412074255166923614160434966346336483759563623890944 22053089680323916251562109913470129011468368061413725370598772473678838439714158761791614746641791602600944553 [1886188556931883,1948351276989572,2018278327504062,2097521293586858,2188074678591204,2292546095156484,2414411464047389,2558409255824041,2731170984941188,2942271455672322,3206065475034369,3545096110807722]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3272 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab88 FermatRank62Midwindow.lab1241) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3273 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3274 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3270 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab88 FermatRank62Midwindow.lab1261) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3271 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3272 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3277 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab47 FermatRank64Midwindow.lab377) : False:=by
  exact _c.finish FermatRank64Midwindow.lab47 FermatRank64Midwindow.lab377 h 1219767446077951 40 90329455330604797478890780440228898216410890374593311831948107928074581859561800570811077297118739586301728653312 45164727665303228542838770968920446760509373931794877812540107221380751761958672062345825292444748667153409210697 [2177129089882125,2221843535482660,2270939480635921,2325094107955925,2385131729171277,2452066037945724,2527157811093613,2611995075372866,2708606652614153,2819626505891006,2948537540319375]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3278 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab155 FermatRank64Midwindow.lab766) : False:=by
  exact _c.finish FermatRank62Midwindow.lab155 FermatRank64Midwindow.lab766 h 721835618979967 41 176424717442587495075958555547322066828927520262877562171773648297020667694456641739865385345935038254495563776 88212358721295728017565720157688837565064191322406966802526828101739245274313217152665068777555203481401660567 [1826177221079042,1898801998304630,1981651205606200,2077047498953055,2188074678591204,2318917299803395,2475399934772402,2665877892891606,2902779201008274,3205430474607441,3605614803099223,4159535032110422]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3276 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab155 FermatRank62Midwindow.lab1663) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3277 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3280 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab31 FermatRank64Midwindow.lab600) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3282 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab64 FermatRank64Midwindow.lab882) : False:=by
  exact _c.finish FermatRank64Midwindow.lab64 FermatRank64Midwindow.lab882 h 721835618979967 41 739978898068314500947073273366355134188838013948668410527318900146786974593530270276084345217996714690983761127931904 369989449034166028719120097512057845775253317221438976950220534190745476433131852129080824774550774638490452816964247 [1728086468551520,1790485636933366,1861135373264274,1941787882811863,2034729334362871,2143000032665161,2270733324566692,2423695317997382,2610179444618794,2842561538866498,3140164267991535,3534927062691382]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3283 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatRank64Midwindow.lab888) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s493 FermatRank64Midwindow.lab888 h 721835618979967 42 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510126201786480553204050377728051390064550474017729419850422785243543263295857027460749408126249623 [1539680588605708,1583437819974279,1632142023636593,1686682382541425,1748174760083207,1818038852102189,1898109151503809,1990798376310771,2099344775006524,2228198230875577,2383645427657043,2574866634738295,2815816977483909]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n3283
