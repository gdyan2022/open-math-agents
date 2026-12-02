import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets01
import FermatRank60Sets13
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank66Sets03
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree113

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3701 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 lab139) : False:=by
  exact _c.finish FermatRank62Midwindow.lab77 lab139 h 1219767446077951 42 571074644700282340376148589817481059856997698655808128148200460934332040314196721669081574958090265580835917239795243286528 285537322350144329814993290577017352412215489220230353865292032706309560532375767230835310793641050135964845190580374721977 [3795564427751510,4001671137160065,4243630612780652,4531689044028856,4880407988608171,5311203602611460,5856917960487146,6570611746700612,7543953519761613,8950142196380314,11160465741159273,15140892493573605,24437787469932738]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3699 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank66Midwindow.lab279) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3700 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3701 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3697 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1655) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3698 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3699 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3681 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1668) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3682 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3697 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3673 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1675) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3674 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3681 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank60Midwindow.lab1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3666 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3673 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3705 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab942 FermatRank62Midwindow.lab942) : False:=by
  exact _c.finish FermatRank62Midwindow.lab942 FermatRank62Midwindow.lab942 h 3000000000000001 40 969161701058334855995033006796573184714756996040826524749653471457631491561363473014475953531064188267908727315306265346075612511828801748992 484580850529171164212291025704483051843292316038012954893450044789874496220646493089648978063447475374545081526309358477652314667926585381673 [5187933561352904,5286798204286742,5395020334219938,5513994468221437,5645406701730800,5791315119140407,5954258368223650,6137404620332660,6344759600386325,6581462948578192,6854220003974155]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3706 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab386 FermatRank62Midwindow.lab386) : False:=by
  exact _c.finish FermatRank62Midwindow.lab386 FermatRank62Midwindow.lab386 h 3000000000000001 41 794546291733382088852560184006040782015687689537780661490784197673284913839498851005455788412217470058304500027885899948752896 397273145866694433177089666273890486553923229330591665293468648521862028444165270918697604781021577111560057628301502010628823 [4806549639033729,4880016235438817,4959711432152822,5046462397524381,5141249549592214,5245243770528749,5359855019027886,5486796632474254,5628171562666436,5786589799712476,5965330987693278,6168573914108640]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3704 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab386 FermatRank62Midwindow.lab942) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3705 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3706 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3707 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab108 FermatRank62Midwindow.lab772) : False:=by
  exact _c.finish FermatRank62Midwindow.lab108 FermatRank62Midwindow.lab772 h 1219767446077951 42 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068323441925498172034355169441340409186741085182570621388161203478044498036596815823413150808653209303522007 [3476030501574755,3640263989595385,3830283574530471,4052679591349302,4316497300532716,4634497357162078,5025281774541751,5517068317247228,6154825814251151,7014870401964842,8237945267712198,10115395871197973,13364178046639301]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab108 FermatRank62Midwindow.lab942) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3704 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3707 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab434 FermatRank62Midwindow.lab980) : False:=by
  exact _c.finish FermatRank62Midwindow.lab434 FermatRank62Midwindow.lab980 h 1219767446077951 41 12712740667734113421640962944096652512251003032604490583852547162772558621431981616087292614595479520932872000446174399180046336 6356370333867120230052381708660106893440158813145089445496757406657130268384062289193462773839126641581365623372295760373361463 [4102870514836643,4360540267089743,4668787347518555,5044123853636633,5511127245836285,6108049754273203,6897865768801371,7992092893294781,9608731293410183,12239209243075837,17272893301653245,30772665133526529]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3711 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab234 FermatRank62Midwindow.lab857) : False:=by
  exact _c.finish FermatRank62Midwindow.lab234 FermatRank62Midwindow.lab857 h 1219767446077951 42 23679324738186064030306344747723364294042816446357389136874204804697183186992968648834699046975894870111480356093820928 11839662369093192391953034108693843924151727202726410456446719677221238320370115506480540890426307379852387948099283767 [3100609439336739,3221777153497744,3359631609210182,3517874764782641,3701391064099541,3916760550918126,4173064560669389,4483199060790571,4866112592847853,5350829181734010,5984171813964551,6846876998155236,8091087880140123]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab234 FermatRank62Midwindow.lab980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3710 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3711 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab36 lab366) : False:=by
  exact _c.finish lab36 lab366 h 1219767446077951 41 3178185166933528355410240736024163128062750758151122645963136790693139655357995404021823153648869880233218000111543599795011584 1589092583466784337089778824217114327498438553343993544402092351699024348026314817891205406262606990193817960725518800718967351 [3231884158468531,3370899236963359,3530548745218125,3715795232876917,3933331251626477,4192405203597469,4506170204701982,4893987998051323,5385582387664144,6029041955007774,6907594334299767,8178875712337209]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab326 lab264) : False:=by
  exact _c.finish FermatRank62Midwindow.lab326 lab264 h 980756872896511 42 24829571616668190276642505750188774437990240298055645671587006177290153557484339093920493387881795939322015625871434373398528 12414785808334269832423845395241915009838701291806269574048163574762107495647391114296956265433181386273519823929346861545193 [2984765920611935,3141320854262748,3324409001446520,3541400237669099,3802672343274546,4123319908928346,4526177669791959,5047511222164263,5748594001891934,6741753446781469,8257535359346379,10855757143512275,16339807557870324]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3713 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab326 FermatRank62Midwindow.lab1667) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3714 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3717 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab23 lab356) : False:=by
  exact _c.finish lab23 lab356 h 1219767446077951 42 5919831184546516007576586186930841073510704111589347284218551201174295796748242162208674761743973717527870089023455232 2959915592273306069321008618628018578229143033762959502026863944419058133642392240840252714148893271726929898935202359 [2586395028871169,2659058678638861,2739883307028602,2830325574209435,2932210738186369,3047857117330865,3180254637338237,3333327022522319,3512327219105503,3724452343990570,3979834841701727,4293208848363700,4686857129272232]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 lab252) : False:=by
  exact _c.finish FermatRank60Midwindow.lab125 lab252 h 980756872896511 43 46248681129269656309192079585397195886802375871791775657957431259174185912095641892255271576124794668186485070495744 23124340564635235702036567152017327174872944006002275175461388781571843022545288987538082274223751259565382183663337 [2439830423159197,2529426415468747,2630745771613380,2746250515683932,2879143964437302,3033672432941498,3215587350396093,3432876961412200,3696970853659870,4024816801565268,4442668112194749,4993486557723917,5752749722421484,6866392162086087]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3716 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1653) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3717 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3718 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3712 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1667) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3713 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3716 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3708 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1673) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3709 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3712 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3702 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1677) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3703 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3708 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank60Midwindow.lab1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n3665 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3702 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3722 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab207 FermatRank62Midwindow.lab832) : False:=by
  exact _c.finish FermatRank62Midwindow.lab207 FermatRank62Midwindow.lab832 h 1219767446077951 41 69711260339389934127947825905454230939574914386695328143090876578897954139916592000620309443126253122660634428685942784 34855630169695327862115042272330960361824994963005006438616509134167732908737176046827575732162136235637841927223981177 [3960887471549605,4196660924455045,4476810769595923,4815167064000407,5231973004304684,5758089670982213,6443008224569095,7371406810387935,8701181696188650,10764407824672570,14398971810646993,22503885920906604]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab93 FermatRank64Midwindow.lab411) : False:=by
  exact _c.finish FermatRank64Midwindow.lab93 FermatRank64Midwindow.lab411 h 1219767446077951 41 292390218086544558272588077986550302646782821711773761611878635998378004640868721494569766378542215977387989626775164562702336 146195109043273978743470632306734639164302660461184159135331122872034993920203281727883734096274079037853449231483740253339257 [3526696964641314,3701722390160893,3905486350099788,4145700064830054,4433104543249707,4783120697438916,5218709730556460,5775623641467278,6512752861785618,7534458324916931,9044955000510319,11505288468895012]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3725 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank64Midwindow.lab583) : False:=by
  exact _c.finish FermatRank62Midwindow.lab121 FermatRank64Midwindow.lab583 h 828652498124287 42 544619221401483860374592389886361179215429018646057251117897473272640266718098375004846167524423852520786206474108928 272309610700746063392283325197336328690037635289698846400428459666902879416974673487202211139213254415057970627886713 [2767102934658030,2934534615564006,3133624196965863,3374287951408200,3671066437045972,4046175799929032,4535342450662990,5199914330838904,6154846922476305,7643625165526271,10287587288697833,16283512028427923,43042364369682713]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3723 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1251) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3724 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3725 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3721 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1270) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3722 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3723 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3728 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab272 FermatRank62Midwindow.lab884) : False:=by
  exact _c.finish FermatRank62Midwindow.lab272 FermatRank62Midwindow.lab884 h 1219767446077951 41 1115380165430238946047165214487267695033198630187125250289454025262367266238665472009924951090020049962570150858975084544 557690082715126061681196410441319497155953496977210994109111928671866629567091355475920023226164560918277596714706048537 [3470402429687273,3638227925304561,3833099002518794,4062126328814146,4335152667925743,4666204490763569,5075979148620520,5596345797836209,6279058986107070,7214135093331324,8573227521015840,10729309184287192]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3730 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab31 lab362) : False:=by
  exact _c.finish lab31 lab362 h 1219767446077951 41 278845041357559736511791303621816923758299657546781312572363506315591816559666368002481237772505012490642537714743771136 139422520678781890898339114386690941765586316998679349795124138608738241368559329227160999641650470787181227311124602649 [2826166021733551,2922383389424960,3030861248501961,3154102503580907,3295341073623562,3458829794516659,3650276020608681,3877521591201734,4151643589404084,4488814636508967,4913613611096913,5465303176882775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3731 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab177 lab258) : False:=by
  exact _c.finish FermatRank62Midwindow.lab177 lab258 h 980756872896511 42 2178476885605935441498369559545444716861716074584229004471589893090561066872393500019384670097695410083144825896435712 1089238442802985031627334084524583139622513771204941076630287807026776129789814095628473165723836818245243597748964807 [2642732171248211,2756668956960903,2887377406986275,3038854956416188,3216479034284911,3427658814539206,3682894871415648,3997579264083277,4395219209684700,4913597232623509,5617547045292970,6628441507547387,8203007788027716]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3731
