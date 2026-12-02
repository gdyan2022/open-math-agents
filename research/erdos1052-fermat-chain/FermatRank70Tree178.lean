import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets02
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank70Links0360
import FermatRank70Sets02
import FermatRank70Sets04
import FermatRank70Tree176
import FermatRank70Tree177

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5735 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1723) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5736 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5743 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1741) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5716 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5735 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank62Midwindow.lab1752) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5710 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab184 FermatRank60Midwindow.lab1164) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5704 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5709 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab937 FermatRank62Midwindow.lab937) : False:=by
  exact _c.completeState row5757 (by simpa only [same5757] using h) (close5757)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5758 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab380) : False:=by
  exact _c.finish FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab380 h 3000000000000001 41 584789359214412558456744533294816503435125909012589020225759587628958108219867352312915612156693152115175679814757200926081024 292394679607207445172232219611056785292463175053319547648961392995047545302524867364098340071930636641741228039948222665258399 [10281954625481822,10946202544217888,11743797350961376,12719372961549876,13939984773159446,15511210790382094,17609454582639872,20553303093042124,24982928510110533,32402810442158868,47383561947813022,93486487709197950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5756 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab380 FermatRank62Midwindow.lab937) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5757 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5758 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab767 FermatRank62Midwindow.lab767) : False:=by
  exact _c.finish FermatRank62Midwindow.lab767 FermatRank62Midwindow.lab767 h 3000000000000001 41 1328637866643306003787724056482874678993804925681071404195886952647614923639580140340071858654529891461238044132743624368001965359104 664318933321657466423150445380154535629436545273774835099870686030766864827682449894688297885434564720123856375021668255467567007841 [6100772221800034,6262596259447051,6442240971375829,6642821609170813,6868224460349148,7123361124628672,7414530523861658,7749945944757845,8140522106027933,8601085327505806,9152298268868331,9823845224040491]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5761 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab101) : False:=by
  exact _c.finish FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab101 h 3000000000000001 42 1089255063262605217204884687987745745918016711273396425369679159725006871334961340414202980989018738484337329519460352 544627531631306715251489385641126289354442330224565364418272555954898062444636017142128644506543499564911559412479391 [5570078199156837,5688948462735729,5819347849860790,5963039145532522,6122163803471541,6299349395063314,6497855846511424,6721777845914103,6976330312612739,7268259615954756,7606450288748859,8002844994509848,8473884207763931]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5759 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab767) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5760 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5761 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab101 FermatRank62Midwindow.lab937) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5756 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5759 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5765 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab975 FermatRank62Midwindow.lab975) : False:=by
  exact _c.finish FermatRank62Midwindow.lab975 FermatRank62Midwindow.lab975 h 3000000000000001 40 11412912370920417167177453897732807060689780684807824414524263278669213418867067987863397902422280892160894102442277098826154220162153151725568 5706456185460235008569654333044411635460955411299158957758979002644207333387343612363980345495173845073450683717443583250777386945808524544769 [8637972078226389,9075290312263479,9586155928437914,10190825915070527,10917748397585103,11808168463595048,12924235562600658,14364168848606076,16292865453161816,19010048419864498,23123469082619864]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5766 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab428 FermatRank62Midwindow.lab428) : False:=by
  exact _c.finish FermatRank62Midwindow.lab428 FermatRank62Midwindow.lab428 h 3000000000000001 41 9356629747430600935307912532717064054962014544201424323612153402063329731517877637006649794507090433842810877036115214817296384 4678314873715325967019348505050434343321348980978556533261275069575809683019561149825048318517890256596225490941255379270398719 [7522183665037811,7816757091996084,8152381372265452,8538280287203783,8986664682319079,9514048165056348,10143325405486626,10907183872746464,11853966638746137,13058320079839550,14641899809529785,16817291124395397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5764 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab428 FermatRank62Midwindow.lab975) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5765 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5766 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5768 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab852 FermatRank62Midwindow.lab852) : False:=by
  exact _c.finish FermatRank62Midwindow.lab852 FermatRank62Midwindow.lab852 h 3000000000000001 41 21258205866292896060603584903725994863900878810897142467134191242361838778233282245441149738472478263379808706123897989888031445745664 10629102933146535012895745073231121310061822087683626175053396337851691496800735245083957149253225019578681178215642079291833661950721 [5010119846464691,5095474127047400,5188398527693488,5289946878218666,5401378130360075,5524208817791431,5660282484052727,5811862846103770,5981760732549614,6173510000266239,6391615992414507,6641914012238390]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5769 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab227) : False:=by
  exact _c.finish FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab227 h 3000000000000001 42 17428081012201683475278155007803931934688267380374342805914866555600109941359381446627247695824299815749397272311365632 8714040506100920192458286219346114145251235983508242503877206546166472596056242461605076311512455068439311171103126271 [4664974120743131,4728987468320958,4798119877823105,4873010970914136,4954411560450517,5043208909958533,5140459206740858,5247429772145765,5365654594526043,5497008363115457,5643806616460328,5808943423533239,5996084101349204]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5767 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab852) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5768 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5769 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5763 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab227 FermatRank62Midwindow.lab975) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5764 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5767 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5773 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab221 FermatRank66Midwindow.lab376) : False:=by
  exact _c.finish lab221 FermatRank66Midwindow.lab376 h 1443671237959933 40 2853228092730104291794363474433201765172445171201956103631065819667303354716766996965849475605570223040223525610569274706538555040538287931392 1426614046365062594149023236698998722553408100031276096460296050482463855128527341297814863881897736299119395856948897908201506486883247373313 [5461637288254039,5881348182925963,6398971664386551,7053294336842248,7906705767334083,9066373992297216,10733203259811984,13333000567427305,17953489675062699,28448071194209861,75561739463960836]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5774 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab59 lab344) : False:=by
  exact _c.finish FermatRank66Midwindow.lab59 lab344 h 1443671237959933 41 2339157436857650233826978133179266013740503636050356080903038350515832432879469409251662448626772608460702719259028803704324096 1169578718428834641540988582471348494704115929915213982196631935163364082066679411721761212717899283898864135432704882736382463 [5034603973543276,5368434980260377,5770696849948739,6264833539101818,6886378599581515,7691901503787655,8777278338825930,10319008579913765,12681520130352781,16758022198772345,25475514159819133,57232657595489074]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5772 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab59 FermatRank66Midwindow.lab376) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5773 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5774 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5777 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab290 FermatRank68Midwindow.lab290) : False:=by
  exact _c.finish FermatRank68Midwindow.lab290 FermatRank68Midwindow.lab290 h 3000000000000001 40 182606597934726674674839262363724912971036490956925190632388212458707414701873087805814366438756494274574305639076433581218467522594450427609088 91303298967364039418465601023931861499739698041446438800872293498901269377860118137374123418588641265958316782614012859136780527686241130513209 [5201866621608581,5301640164497350,5410884990995158,5531016934346102,5663748824974748,5811172676290891,5975870760597127,6161068160525964,6370846063084597,6610446019426721,6886713894624238]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab118 FermatRank68Midwindow.lab118) : False:=by
  exact _c.finish FermatRank68Midwindow.lab118 FermatRank68Midwindow.lab118 h 3000000000000001 41 149706075958889614964926600523473024879392232707222789177794454433013275704286042192106396712113446941484974032577843437076742144 74853037979445444435094268932286153292042407980593409816560276203904018018439226348084360406458262936715962108431336916350569159 [4818214743049260,4892342486693867,4972771432491482,5060340691748994,5156045285535381,5261074119349033,5376859625468260,5505143481081919,5648064822193494,5808280480718747,5989131680667927,6194879578512991]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5776 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab118 FermatRank68Midwindow.lab290) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5777 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5778 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5781 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab316 FermatRank68Midwindow.lab316) : False:=by
  exact _c.finish FermatRank68Midwindow.lab316 FermatRank68Midwindow.lab316 h 3000000000000001 40 2853228092730104291794363474433201765172445171201956103631065819667303354716766996965849475605570223040223525610569274706538555040538287931392 1426614046365063115969036787720320700140622762061423079206466154440874856221480656959147825738644240038489884909857997806744026263176804628169 [5201840298642220,5301612120999367,5410855011163076,5530984761882452,5663714152774394,5811135132743667,5975829891118397,6161023402231948,6370796709412306,6610391169655340,6886652380118282]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5782 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab138 FermatRank68Midwindow.lab138) : False:=by
  exact _c.finish FermatRank68Midwindow.lab138 FermatRank68Midwindow.lab138 h 3000000000000001 41 2339157436857650233826978133179266013740503636050356080903038350515832432879469409251662448626772608460702719259028803704324096 1169578718428835069343858079345640791103348331821380625198828034082491009631942907473961429331457557738980219370887154112952119 [4818192710484541,4892319203088024,4972746760237520,5060314470567296,5156017327415675,5261044202044447,5376827484026847,5505108796678847,5648027207190091,5808239458352511,5989086656949699,6194829802559760]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5780 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab138 FermatRank68Midwindow.lab316) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5781 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5782 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5784 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab197 FermatRank68Midwindow.lab197) : False:=by
  exact _c.finish FermatRank68Midwindow.lab197 FermatRank68Midwindow.lab197 h 3000000000000001 41 22290844474453939779643464644009388790409727900015282059617701716150807458724742163795699028168517367501746293832572458644832461254205374464 11145422237227066957177532130275918754639046275803175010875685370182377402093128492476487120662714767151266834176013519881437003162757665759 [4707682700956116,4775643397758510,4849237557182211,4929195927674893,5016381355445979,5111820046503048,5216742147887292,5332635058610058,5461314385909697,5605019758459747,5766546285467437,5949428156202977]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5785 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab318 FermatRank62Midwindow.lab318) : False:=by
  exact _c.finish FermatRank62Midwindow.lab318 FermatRank62Midwindow.lab318 h 3000000000000001 42 18274667475450392451773266665463015732347684656643406882054987113404940881870854759778612879896661003599239994211162528940032 9137333737725283295507878779794705306371382863144733693204901480919963924626609837058988256728840075595030285341215209074209 [4407599476086263,4458623509550565,4513485813868324,4572636415118403,4636598553073210,4705984201130465,4781513708954210,4864040904693499,4954585513147505,5054375504450602,5164903113185910,5287999969051792,5425939404491267]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5783 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab318 FermatRank68Midwindow.lab197) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5784 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5785 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5779 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab318 FermatRank68Midwindow.lab316) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5780 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5783 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5775 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab318 FermatRank66Midwindow.lab312) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n5776 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5779 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n5775
