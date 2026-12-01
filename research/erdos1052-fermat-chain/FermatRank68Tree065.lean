import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets03
import FermatRank62Sets06
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Extra0207
import FermatRank68Sets02
import FermatRank68Sets04
import FermatRank68Tree064

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2133 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab505 FermatRank64Midwindow.lab505) : False:=by
  exact _c.completeState row2133 (by simpa only [same2133] using h) (close2133)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2131 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab505 FermatRank62Midwindow.lab1614) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2132 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2133 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2135 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab713 FermatRank64Midwindow.lab713) : False:=by
  exact _c.completeState row2135 (by simpa only [same2135] using h) (close2135)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2136 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab547 FermatRank62Midwindow.lab547) : False:=by
  exact _c.finish FermatRank62Midwindow.lab547 FermatRank62Midwindow.lab547 h 3000000000000001 39 397279207773824020058671850427275808189103119729900598237011138633072459398645295702701995889064760858238998552914109992534016 198639603886912612341991818735606628711981850651000972502188694500500785210456067636337770640384543805346416251405528807350033 [12861998624447154,14080045937305572,15641371272651818,17714895023043944,20602113470371078,24898912287810916,31970914933066284,45789194802666938,84810333152637934,932019595668408139]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2134 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab547 FermatRank64Midwindow.lab713) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2135 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2136 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2130 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab547 FermatRank62Midwindow.lab1614) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2131 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2134 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2139 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab643 FermatRank64Midwindow.lab643) : False:=by
  exact _c.completeState row2139 (by simpa only [same2139] using h) (close2139)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2140 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab294 FermatRank64Midwindow.lab294) : False:=by
  exact _c.finish FermatRank64Midwindow.lab294 FermatRank64Midwindow.lab294 h 3000000000000001 39 25425869297524737283754998427345651724102599662713638287168712872516637401513298924972927736900144694927295907386503039522177024 12712934648762411839468791026713301149374769295637563301201872801966672482801937461073656260134085016337390670374998337109492169 [11477594849037350,12399696641849343,13546872221369806,15012983505581880,16952509366517029,19638901040152614,23606426183348616,30058489057869153,42392712002536003,75391198208831684]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2138 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab294 FermatRank64Midwindow.lab643) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2139 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2140 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2142 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab389 FermatRank64Midwindow.lab840) : False:=by
  exact _c.finish FermatRank64Midwindow.lab389 FermatRank64Midwindow.lab840 h 2887385612654527 39 3785845661298042026600031743432701635757150009246328351051690552170204821971480723080021772775969130189057246569587392329320753645165215744 1892922830649027823500135297333929791833593807142632830730195956124943985487669231221240208338926944199728005136556833612410045003201662769 [10840208672390453,11687335522936499,12736447901653016,14069564887276558,15820063815607900,18220340171838250,21714636044247805,27271683106127716,37482882208876494,62407672403918285]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2143 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab299 FermatRank64Midwindow.lab812) : False:=by
  exact _c.finish FermatRank62Midwindow.lab299 FermatRank64Midwindow.lab812 h 2887385612654527 40 3103743810733000156708373831463092251477368122889848423726649520570878589051916372677359342883318444204992176194641484316672 1551871905366506933818358942607700069656048993303658110296200266660703189894117535635398366188739887190717452702171244416719 [9054802805031262,9579459140186125,10201679159850439,10951466591930639,11872533076371205,13031136099306291,14532766872204620,16556236048828532,19430768397399839,23836279573151141,31439802615379622]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2141 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab299 FermatRank64Midwindow.lab840) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2142 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2143 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2137 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab299 FermatRank62Midwindow.lab1858) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2138 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2141 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2129 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab299 FermatRank62Midwindow.lab1919) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2130 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2137 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2148 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab757 FermatRank64Midwindow.lab757) : False:=by
  exact _c.finish FermatRank64Midwindow.lab757 FermatRank64Midwindow.lab757 h 3000000000000001 37 924278725902842291650398374861499422792272951476154382580979138713428911614131035908208440619133088425062804338278171955400574620401664 462139362951422932281868140750310056848714343903634223480882393550479065890185665062959505381866678744315071538897145023873282156515789 [9571548376385194,10191688900917085,10941067508181597,11864783665619374,13031683182950105,14552356401551570,16616430943252936,19578540298133213]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2149 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab257 FermatRank66Midwindow.lab257) : False:=by
  exact _c.finish FermatRank66Midwindow.lab257 FermatRank66Midwindow.lab257 h 3000000000000001 38 462139362951421145825199187430749711396136475738077191290489569356714455807065517954104220309566544212531402169139085977700287310200832 231069681475711626197930012358775676923782429379058933778118482620491896595187593021472483197478950979721095163169500331490517833900911 [8336438040570684,8757461941881552,9250610437561479,9836152914442070,10542738949709293,11412228444576866,12508297804861146,13932782124063766,15859295734084160]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2147 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab257 FermatRank64Midwindow.lab757) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2148 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2149 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2151 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab352 FermatRank66Midwindow.lab352) : False:=by
  exact _c.finish FermatRank66Midwindow.lab352 FermatRank66Midwindow.lab352 h 3000000000000001 38 757749953792236366383880329947044006708341826877404400323889043108124655530253020673183433321122667042234418016269893632 378874976896119958392330052292336335185710829537561603859691734196366014114664884978990710769361993490300555852295410739 [8110210657945172,8501607082472305,8957931327233490,9496800722803835,10142840041561691,10931550295795567,11916058837428062,13179609049701592,14860423512730343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab274 FermatRank64Midwindow.lab274) : False:=by
  exact _c.finish FermatRank64Midwindow.lab274 FermatRank64Midwindow.lab274 h 3000000000000001 39 378874976896118183191940164973522003354170913438702200161944521554062327765126510336591716660561333521117209008134946816 189437488448060110415436746040016850173600284698183868390934538759243258541895716222347165528658294000409527643307490961 [7251590974865146,7532513486781368,7853186211256365,8222688415298822,8653092270114422,9160806842147303,9768717785284543,10509732507605502,11432940285211584,12614953012490248]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab274 FermatRank66Midwindow.lab352) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2151 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2152 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2146 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab274 FermatRank64Midwindow.lab757) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2147 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2150 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2155 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab730 FermatRank64Midwindow.lab730) : False:=by
  exact _c.finish FermatRank64Midwindow.lab730 FermatRank64Midwindow.lab730 h 3000000000000001 38 1805231886528988850879684325901366060141158108351864028478474880299665842996349679508219610584244313330200789723199554600391747305472 902615943264499003870517423738347358261127854157641031915522073749022371790692587159559835313272480645638119275430460649524866379853 [7491520190397393,7807441648032409,8171167683540838,8594436966386618,9093174117615831,9689538191559897,10415304630099264,11317716636284087,12470201068326614]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab232 lab232) : False:=by
  exact _c.finish lab232 lab232 h 3000000000000001 39 902615943264494425439842162950683030070579054175932014239237440149832921498174839754109805292122156665100394861599777300195873652736 451307971632249814546578911056310010844019356171771766706024788447739273920274725598649786443198322411337359521778575182031386936047 [6764866844872878,6995907731433070,7257159438725366,7554962011276448,7897562956500481,8295892936262572,8764753503614857,9324697044859665,10005120208472473,10849594830721655]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2154 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab232 FermatRank64Midwindow.lab730) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2155 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2156 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab354 lab354) : False:=by
  exact _c.finish lab354 lab354 h 3000000000000001 39 1479980378500461653093516269427820325602230130619930469382595787320555967832525431002311393205317709066864097688027136 739990189250235186739253525459996418610761705252554794145063759137756580775435224995776681918125803558654978862446003 [6618886072407880,6835888725941562,7080576132797121,7358607215906919,7677295954437033,8046264178869973,8478429801074259,8991550401903964,9610723915201987,10372618554556116]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2159 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab179 FermatRank64Midwindow.lab179) : False:=by
  exact _c.finish FermatRank64Midwindow.lab179 FermatRank64Midwindow.lab179 h 3000000000000001 40 739990189250230826546758134713910162801115065309965234691297893660277983916262715501155696602658854533432048844013568 369995094625117849657266840647980699878973989797319008977170205917235045801361988917506999973739038659656463498714897 [6074495837571331,6238427630590477,6420825694992845,6624996489780951,6855085957686124,7116364004777559,7415633073977139,7761828917224073,8166928021578663,8647361283155550,9226297212781647]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2157 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab179 lab354) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2158 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2159 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2153 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab179 FermatRank64Midwindow.lab730) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2154 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2157 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2145 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab179 FermatRank64Midwindow.lab757) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2146 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2153 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2163 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab653 FermatRank64Midwindow.lab653) : False:=by
  exact _c.finish FermatRank64Midwindow.lab653 FermatRank64Midwindow.lab653 h 3000000000000001 38 29576919228890953332812747995567981529352734447236940242591332438829725171652193149062670099812258829602009738824901502572818387852853248 14788459614445549485343597179439888843451959410705780198017002726931457238791996465197091475341433260930038654308392411410329537517194423 [7717243436643186,8059764811959430,8455922002718973,8919383534897408,9468893456673180,10130868280189712,10943770194183328,11965856356231859,13289793951486855]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2164 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab119 FermatRank66Midwindow.lab119) : False:=by
  exact _c.finish FermatRank66Midwindow.lab119 FermatRank66Midwindow.lab119 h 3000000000000001 39 24247998521351563724284170558305408214666938460076940810364449379459988976968096661541869866275925345351501376520636596224 12123999260675851500774233549353994289208359641586712222844219866520792075620645971978486873947723171666724154690876704073 [6789851503108584,7023337523006884,7287481652565354,7588746575803554,7935548688881926,8339056733257831,8814417064339703,9382697440457763,10074094161068310,10933476883052494]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2162 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab119 FermatRank64Midwindow.lab653) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2163 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2164 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n2162
