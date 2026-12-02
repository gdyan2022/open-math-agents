import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets01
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
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets09
import FermatRank68Sets00
import FermatRank68Sets04
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree212
import FermatRank70Tree213

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6871 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 FermatRank62Midwindow.lab1753) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6872 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6879 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6863 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab187 FermatRank60Midwindow.lab1165) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6864 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6871 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6908 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab387 FermatRank62Midwindow.lab943) : False:=by
  exact _c.finish FermatRank62Midwindow.lab387 FermatRank62Midwindow.lab943 h 1219767446077951 41 208291899518984838420681416491618997130314009261907964053271991940765358172872133955743845636653097858931273985298656212645614452736 104145949759493365389038665537675810462718716265927786835286270662459745986183135522273219704529060796521546574961457365618793892957 [4512872620528986,4839513291092131,5238087488940774,5735297468170694,6372927802901089,7220245069499977,8401037818243862,10160404291926248,13061572777106242,18749999370703660,34955638861960766,447694951209422932]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6909 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab109 FermatRank62Midwindow.lab773) : False:=by
  exact _c.finish FermatRank62Midwindow.lab109 FermatRank62Midwindow.lab773 h 1219767446077951 42 387973896263139021435159102997964242715973424281753532687708720454509105855360876686393927105987626796460289480720937648128 193986948131571962294140252308960884882991692331311081796452470150622260240703451201325678162462200486508106926203129810013 [3323351981794516,3469279909593031,3636963399654548,3831659438006778,4060467106321638,4333211909853173,4663893656987136,5073166666849784,5592826825945397,6274495274205370,7207923496470536,8564173803731305,10714660867071327]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6907 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab109 FermatRank62Midwindow.lab943) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6908 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6909 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6912 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab435 FermatRank62Midwindow.lab981) : False:=by
  exact _c.finish FermatRank62Midwindow.lab435 FermatRank62Midwindow.lab981 h 1219767446077951 41 3332670392303757414730902663865903954085024148190527424852351871052245730765954143291901530186449565742900383764778499402329831243776 1666335196151896284033464622783584939977917039779208073633821300867800018951554640870814761373495590382822217670095816689153434350717 [3886956446498664,4111727886038804,4377869974760432,4697962186388073,5090259226397737,5582298372301163,6217659060519597,7069636204845763,8271772552737918,10095774219529199,13192530244164187,19608020233778072]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6913 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab235 FermatRank62Midwindow.lab858) : False:=by
  exact _c.finish FermatRank62Midwindow.lab235 FermatRank62Midwindow.lab858 h 1219767446077951 42 6207582340210224342962545647967427883455574788508056523003339527272145693685774026982302833695802028743364631691535002370048 3103791170105155937479065743084594239589605401075255913330434391380871715369886112885662718039135392896905426635117911241853 [2978550375138650,3087119098484743,3209973443234630,3350131557910303,3511526200889335,3699379589109857,3920779063600516,4185591391085578,4507973367387817,4908987778125858,5421399411410963,6099112582700647,7037498697598394]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6911 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab235 FermatRank62Midwindow.lab981) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6912 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6913 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6916 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab37 lab367) : False:=by
  exact _c.finish lab37 lab367 h 1219767446077951 41 833167598075939353682725665966475988521256037047631856213087967763061432691488535822975382546612391435725095941194624850582457810944 416583799037975192907953122805149420436665788390079251606670808210503089760465937674100534850074234822534878462759785437173403312509 [3096397674136776,3220258037749986,3361623711085360,3524487943662728,3714158507764780,3937847108337068,4205607172152875,4531886501635246,4938222821726937,5458200951999736,6147245319246933,7103818616958141]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6917 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab73 lab288) : False:=by
  exact _c.finish FermatRank64Midwindow.lab73 lab288 h 980756872896511 42 6509121859968276200646294265363093660322312789434623876664749748148917442902254186116995176145409308091602312040583006645175451648 3254560929984185703322025596536183437228615334626577758035255599458784830982112522414867866099428896104305540497899250745360514787 [2871490500174698,3013170599484253,3177803970628407,3371460183580803,3602555649252162,3883109274076989,4230900912273363,4673392997882874,5255360523505049,6055085865532368,7222916542990469,9088983022017164,12546516570920335]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6915 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab73 FermatRank62Midwindow.lab1739) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6916 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6917 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6918 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank64Midwindow.lab777) : False:=by
  exact _c.finish FermatRank60Midwindow.lab126 FermatRank64Midwindow.lab777 h 721835618979967 43 12124184258223094419848721968686382584874169508804797896490897514203409557980027396449810222062113337389384046272529301504 6062092129111657414338018458019612117466609142393927329101902341304352488245577270703852561478969733794561564949688352483 [2365331413694460,2500906026023101,2660859201001788,2852416039605426,3085969697380619,3377031569724401,3749824327547956,4244396130122885,4932067826618617,5953362739459205,7628821220015926,10883080001868642,19935856298717766,176855332075574156]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6914 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank62Midwindow.lab1739) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6915 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6918 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6910 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank62Midwindow.lab1748) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6911 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6914 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6906 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1159) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6907 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6910 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6862 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1165) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n6863 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6906 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6808 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab126 FermatRank60Midwindow.lab1168) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n6809 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6862 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6923 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab828 FermatRank62Midwindow.lab828) : False:=by
  exact _c.finish FermatRank62Midwindow.lab828 FermatRank62Midwindow.lab828 h 3000000000000001 40 57768301829809737460987242024705970450913612767117242594918851674901953297095590305629974911552548614610043533246742778245055636307968 28884150914905070659977942051628598502496324738992183981879384452643942702781292705740859381319958115153560403916706292854207966767607 [5721631194577481,5857896439748626,6008525776816175,6175916812175658,6363032190988387,6573576469825990,6812243865761292,7085072388504217,7399961757804140,7767450862656970,8201920331077397]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6924 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab201 FermatRank62Midwindow.lab201) : False:=by
  exact _c.finish FermatRank62Midwindow.lab201 FermatRank62Midwindow.lab201 h 3000000000000001 41 47360094758683962577534070190181181972164724643768741783167568414857068585859482017382071179930130224177281430752067584 23680047379342166249869600840523672450409587294240927169904163796500225036076510984335336388031489002675119601994344457 [5249114160140365,5349375460949776,5458992756885931,5579339739407050,5712072861257775,5859208038191500,6023223750214736,6207201788139020,6415022720880016,6651642623920239,6923493416009835,7239076400398216]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6922 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab201 FermatRank62Midwindow.lab828) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6923 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6924 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6926 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab389 FermatRank62Midwindow.lab945) : False:=by
  exact _c.finish FermatRank62Midwindow.lab389 FermatRank62Midwindow.lab945 h 1219767446077951 41 198642634886727178974801460734957692270578393232257808736106864872708662197944768863433690678265664919787668214129120075841536 99321317443364491844929920232829158933516710886437713847698802783701781119530684011153638257218008330320305556392209339273737 [4512816575968433,4839447228741650,5238008112636360,5735199803504165,6372803956211984,7220081686029587,8400810307117098,10160061725350720,13060989501004511,18748759888219269,34951192200033831,446942412094771950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6928 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab62 FermatRank62Midwindow.lab1199) : False:=by
  exact _c.finish lab62 FermatRank62Midwindow.lab1199 h 1219767446077951 41 189440379034735850310136280760724727888658898575074967132670273659428274343437928069528284719720520896709125723008270336 94720189517369007918336664604755685551061899564122558925102647007890101572108751764871965243198191801331540531276789129 [3586682226028287,3769549080291760,3983038235462574,4235544439897886,4538839462735793,4909960094637524,5374522242661499,5972898842986080,6772634542965840,7895928641270891,9588934371686147,12432322996425484]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6929 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 lab152) : False:=by
  exact _c.finish FermatRank62Midwindow.lab112 lab152 h 1219767446077951 42 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151111566844966311886020867449615396536150082695829383362994470145917293699314137643663288538167762836673033 [3323322311894617,3469246788302748,3636926089247927,3831616964223225,4060418153274697,4333154652804136,4663825485150048,5073083700939728,5592723027144920,6274360672394063,7207740317383937,8563906864576083,10714229114759523]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1199) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6928 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6929 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6925 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1247) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6926 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6927 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab112 FermatRank62Midwindow.lab1266) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6922 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6925 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab267 FermatRank62Midwindow.lab881) : False:=by
  exact _c.finish FermatRank62Midwindow.lab267 FermatRank62Midwindow.lab881 h 1219767446077951 41 757761516138943401240545123042898911554635594300299868530681094637713097373751712278113138878882083586836502892033081344 378880758069475214291470950621145088080973235304013274268556196317739691957261401682704996388251887431798863665348322217 [4421048585300284,4731493870082745,5108616254290028,5576481386777170,6172320109872474,6956957324488074,8037020665697013,9618052495395630,12153842140083481,16883315081146446,28822892777003295,117322441623207943]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab56 FermatRank68Midwindow.lab390) : False:=by
  exact _c.finish FermatRank68Midwindow.lab56 FermatRank68Midwindow.lab390 h 1219767446077951 41 189440379034735850310136280760724727888658898575074967132670273659428274343437928069528284719720520896709125723008270336 94720189517369058663300304610560698305195377484881932280362769682174838604401484356009442841406780515600238664402468009 [3426113423805695,3588382324609457,3776414633716478,3996875111115653,4258944268062616,4575629084214756,4965988513600994,5459116697406708,6101749008119273,6974022012603542,8225803993079611,10173629357139922]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6935 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab166 FermatRank68Midwindow.lab323) : False:=by
  exact _c.finish FermatRank62Midwindow.lab166 FermatRank68Midwindow.lab323 h 980756872896511 42 1480002961208873830547939693443161936630147645117773180723986512964283393308108813043189724372816569505540044711002112 740001480604446795973236497604552352654018647819177136567277144642443891336718472621605275555992619926303323566751287 [3145532653775578,3324508816514102,3535746509102855,3788832796840450,4097571003311649,4482584840297830,4976124659236197,5631604784991364,6544371525701010,7902898047831871,10139215595492239,14510106089886441,26861951759581583]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab166 FermatRank62Midwindow.lab1727) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6934 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6935 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab166 FermatRank62Midwindow.lab1732) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6932 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6938 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab437 FermatRank62Midwindow.lab983) : False:=by
  exact _c.finish FermatRank62Midwindow.lab437 FermatRank62Midwindow.lab983 h 1219767446077951 41 3178282158187634863596823371759323076329254291716124939777709837963338595167116301814939050852250638716602691426065921213464576 1589141079093834194394563437261311853554963548962180974170278457890701285827731501803591104598679661290409674012636618856041897 [3886914870047724,4111680199009337,4377814528510609,4697896655516112,5090180215335254,5582200708739119,6217534438832309,7069470352509265,8271538621879839,10095414858987481,13191896826430171,19606574358673222]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6938
