import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Sets09
import FermatRank64Sets11
import FermatRank66Tree163

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5304 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank62Midwindow.lab1739) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5305 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5306 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5300 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank62Midwindow.lab1748) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5301 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5304 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5296 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1159) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5297 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5300 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5278 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1165) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n5279 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5296 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5240 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1168) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n5241 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5310 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab201 FermatRank62Midwindow.lab828) : False:=by
  exact _c.finish FermatRank62Midwindow.lab201 FermatRank62Midwindow.lab828 h 1219767446077951 37 47360094758683962577534070190181181972164724643768741783167568414857068585859482017382071179930130224177281430752067584 23680047379342166249869600840523672450409587294240927169904163796500225036076510984335336388031489002675119601994344457 [4737005461590085,5149468075119733,5671520198699660,6353529207091786,7282311640462735,8621387081871858,10719702451207009,14478464654428291]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5312 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab389 FermatRank62Midwindow.lab945) : False:=by
  exact _c.finish FermatRank62Midwindow.lab389 FermatRank62Midwindow.lab945 h 1219767446077951 37 198642634886727178974801460734957692270578393232257808736106864872708662197944768863433690678265664919787668214129120075841536 99321317443364491844929920232829158933516710886437713847698802783701781119530684011153638257218008330320305556392209339273737 [4072541788069074,4355502505867485,4700776511340323,5131494561030042,5683852177162040,6417850387581855,7440717700589429,8964760345897694]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5313 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1199) : False:=by
  exact _c.finish FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1199 h 828652498124287 38 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151111566844966311886020867449615396536150082695829383362994470145917293699314137643663288538167762836673033 [3006815425047511,3236762008854795,3520989454837862,3881290089997434,4352923937677371,4996923661832947,5928907080370789,7397674098405061,10054536361222733]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5311 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1247) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5312 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5313 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5309 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1266) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5310 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5311 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5316 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab267 FermatRank62Midwindow.lab881) : False:=by
  exact _c.finish FermatRank62Midwindow.lab267 FermatRank62Midwindow.lab881 h 1219767446077951 37 757761516138943401240545123042898911554635594300299868530681094637713097373751712278113138878882083586836502892033081344 378880758069475214291470950621145088080973235304013274268556196317739691957261401682704996388251887431798863665348322217 [3989726772100256,4258344483074470,4584655612824384,4989483346063784,5505042260156531,6183962066211622,7118504018188783,8486516907702027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5317 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab166 FermatRank62Midwindow.lab1727) : False:=by
  exact _c.finish FermatRank62Midwindow.lab166 FermatRank62Midwindow.lab1727 h 721835618979967 38 1480002961208873830547939693443161936630147645117773180723986512964283393308108813043189724372816569505540044711002112 740001480604446795973236497604552352654018647819177136567277144642443891336718472621605275555992619926303323566751287 [2845958115320761,3091858455629529,3402146256356412,3805920372168281,4352923937677369,5135799261751158,6349045330007747,8482063910441273,13219272184242201]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5315 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab166 FermatRank62Midwindow.lab1732) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5316 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5317 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5320 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab437 FermatRank62Midwindow.lab983) : False:=by
  exact _c.finish FermatRank62Midwindow.lab437 FermatRank62Midwindow.lab983 h 1219767446077951 37 3178282158187634863596823371759323076329254291716124939777709837963338595167116301814939050852250638716602691426065921213464576 1589141079093834194394563437261311853554963548962180974170278457890701285827731501803591104598679661290409674012636618856041897 [3507703663213799,3700512179108403,3928807910201829,4203381218093364,4539890462326038,4961956185545884,5506959074394331,6237767958096410]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5321 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab237 FermatRank62Midwindow.lab1217) : False:=by
  exact _c.finish FermatRank62Midwindow.lab237 FermatRank62Midwindow.lab1217 h 828652498124287 38 5920011844835495322191758773772647746520590580471092722895946051857133573232435252172758897491266278022160178844008448 2960005922417789399937877686859474246499291155942869552143879308082338742082994198962057694474107288471031431797378473 [2694857347898087,2869517581080124,3080246856433415,3339504582305465,3666235412200232,4090720004615479,4664545523242083,5483345807766645,6746569889357308]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5319 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab237 FermatRank62Midwindow.lab1282) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5320 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5321 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5323 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab76 FermatRank64Midwindow.lab910) : False:=by
  exact _c.finish FermatRank64Midwindow.lab76 FermatRank64Midwindow.lab910 h 721835618979967 38 6207582340210224342962545647967427883455574788508056523003339527272145693685774026982302833695802028743364631691535002370048 3103791170105157569588881420777475619358026459574994858885370230535966594948902515365427396000095551415961313108011606643767 [2597995173738509,2794286286120273,3036450277387191,3342695376208849,3742335697144550,4285782058589352,5067684248241782,6289098522716535,8465471462016472]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5324 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank64Midwindow.lab915) : False:=by
  exact _c.finish FermatRank60Midwindow.lab144 FermatRank64Midwindow.lab915 h 721835618979967 39 11562523134444326801155778855024702629923028477482602974406144632533464010219600101899919721662629449262031599304704 5781261567222268500349036866422386207247144589135699070940700079441508404091799828744426663827087391061716484789303 [2145287269991955,2262709297991291,2401245598464283,2567153780828846,2769435259912178,3021524265765112,3344399671464813,3772746373530887,4368333478773853,5252863347250237]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5322 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank62Midwindow.lab1981) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5323 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5324 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5318 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank62Midwindow.lab1986) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5319 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5322 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5314 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank62Midwindow.lab1993) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5315 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5318 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5308 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab144 FermatRank60Midwindow.lab1529) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5309 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5314 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5328 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab208 FermatRank62Midwindow.lab833) : False:=by
  exact _c.finish FermatRank62Midwindow.lab208 FermatRank62Midwindow.lab833 h 1219767446077951 37 18274946324746587678708871115943140595258639668921492871539881751269830483629916509881758915859794192396291984567519510790144 9137473162373393495474375375508127957067491657646994062886912945506529221285308510827384836511763735933730525967141116097043 [3392531308784512,3569133369544859,3776983686668386,4025180900354687,4326735714098739,4700926661704457,5177591282685655,5805502080844266]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5330 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab94 FermatRank64Midwindow.lab412) : False:=by
  exact _c.finish FermatRank64Midwindow.lab94 FermatRank64Midwindow.lab412 h 1219767446077951 37 76650680469669911687159332957084778371255693397916093237071212188878055076810893337063100947826398220344537056039485354185144139776 38325340234835422673204895851375143676581760697422867497192049182256878386773787761643927917979529234912409558639182801572423327763 [3037591258250094,3168769844260988,3320353220990062,3497503835882668,3707286006035510,3959630587382780,4268953093799596,4657007394783090]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5331 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab122 FermatRank64Midwindow.lab584) : False:=by
  exact _c.finish FermatRank62Midwindow.lab122 FermatRank64Midwindow.lab584 h 828652498124287 38 142773018162082716239913055593305785900458122413449163058905326181795550653358722733451241530154642128096031129433746178048 71386509081042481274204507353456717731481887962060909866758499003088979494921455216703291726939585939912269455950536040467 [2415240248576248,2547043553502228,2702729587230867,2889436371212901,3117461202666847,3402225979283715,3767918101725372,4254749639460204,4934862578258554]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5329 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab122 FermatRank62Midwindow.lab1252) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5330 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5331 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5327 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab122 FermatRank62Midwindow.lab1271) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5328 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5329 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5334 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab50 FermatRank64Midwindow.lab381) : False:=by
  exact _c.finish FermatRank64Midwindow.lab50 FermatRank64Midwindow.lab381 h 1219767446077951 37 292399141195945402859341937855090249524138234702743885944638108020317287738078664158108142653756707078340671753080312172642304 146199570597974509814092136207656108355238413228551363858460883120966984998777415287416800295747156185513298537352185558839283 [2991279978309808,3117029276876591,3261995052961618,3430946588963646,3630373741412332,3869339752848454,4160897121191238,4524553862315479]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5335 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab178 FermatRank64Midwindow.lab780) : False:=by
  exact _c.finish FermatRank62Midwindow.lab178 FermatRank64Midwindow.lab780 h 721835618979967 38 571092072648330864959652222373223143601832489653796652235621304727182202613434890933804966120618568512384124517734984712192 285546036324170129066331528760604016074588021626899669055289664422423941604297229813869186686299525628509455501124647575213 [2310348029957924,2456450871465874,2632151464886329,2847457431633387,3117461202666846,3466039372889316,3933331687157927,4592429535162159,5591920954835818]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5333 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab178 FermatRank62Midwindow.lab1734) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5334 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5335 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5338 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab104 FermatRank64Midwindow.lab427) : False:=by
  exact _c.finish FermatRank64Midwindow.lab104 FermatRank64Midwindow.lab427 h 1219767446077951 37 1226410887514718586994549327313356453940091094366657491793139395022048881228974293393009615165222371525512592896631765666962306236416 613205443757367659876289764327538519513351030791257723999788935017923198901484455160033221906580014108018192899287504167961532079603 [2711878266340960,2807268859347678,2915689069963713,3040004205143639,3183986162706731,3352702789587539,3553126759332017,3795123335782425]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5339 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab41 FermatRank64Midwindow.lab593) : False:=by
  exact _c.finish FermatRank64Midwindow.lab41 FermatRank64Midwindow.lab593 h 828652498124287 38 2284368290593323459838608889492892574407329958615186608942485218908728810453739563735219864482474274049536498070939938848768 1142184145296681371375570009847170886451268316336208164811586633734673526110861632112801042933902888639227808838505829015027 [2209764741190138,2314000882852111,2435255391788136,2578066563646326,2748743763852254,2956324779139869,3214229438209188,3543281776154694,3977633550824434]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n5339
