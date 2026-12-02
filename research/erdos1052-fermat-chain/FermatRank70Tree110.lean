import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets20
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank68Sets00
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Sets00
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree109

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3573 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab3 lab267) : False:=by
  exact _c.finish FermatRank68Midwindow.lab3 lab267 h 980756872896511 42 10767945889655461499669411510891378417011918169148881527794903538277349753235982223163427398015474510856192 5383972944827816073880150199909005893265346605988186266259558195620173790114230561012935371633820364853711 [2650212639413613,2765008484057133,2896757343005592,3049514048157012,3228738575208575,3441962441861181,3699874100361561,4018166648832631,4420855319435086,4946637219983819,5662135373096149,6692635010068504,8304873752381341]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3571 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab3 FermatRank62Midwindow.lab1679) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3572 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3573 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3575 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab22 lab355) : False:=by
  exact _c.finish lab22 lab355 h 1219767446077951 42 172287134234487383994710584174262054672190690706382104444718456612437596051775715570614838368247592173699072 86143567117245090862455435511639773132911981078412676837177592270823294509504495299712998299675091747968457 [2586403662907409,2659068027215800,2739893480700984,2830336708995743,2932223003554111,3047870727434006,3180269867178988,3333344231776057,3512346888248953,3724475130906739,3979861673825170,4293241079646615,4686896822630807]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3576 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 lab251) : False:=by
  exact _c.finish FermatRank60Midwindow.lab117 lab251 h 980756872896511 43 1345993236206932687458676438861422302126489771143610190974362942284668719154497777895428424751934313857024 672996618103478204703483220302872232532485625096825084519093172436315254702267311673185319417447161987351 [2439837927700620,2529434673342155,2630754922167839,2746260736696494,2879155486649989,3033685561820543,3215602499709111,3432894706911129,3696992022569545,4024842629405933,4442700534878854,4993528798652793,5752807594040109,6866477356934670]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3574 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank68Midwindow.lab411) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3575 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3576 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3570 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank62Midwindow.lab1679) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3571 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3574 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3562 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank62Midwindow.lab1690) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3563 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3570 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3554 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank62Midwindow.lab1693) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3555 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3562 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3542 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank62Midwindow.lab1695) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3543 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3554 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3464 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab117 FermatRank60Midwindow.lab1121) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n3465 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3542 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3581 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab21 FermatRank62Midwindow.lab1017) : False:=by
  exact _c.finish FermatRank66Midwindow.lab21 FermatRank62Midwindow.lab1017 h 1219767446077951 40 16230669954373455678382070608920139435054012268536560547318972526750164348898879849265913467905768298131750912 8115334977186797426766927720136782755080735204809124682293605180044641984656707845307384046009017907227191231 [4664818323163508,5029015856005695,5479319300494846,6050358984609953,6798210513598330,7820035848463595,9300151554052635,11636000528417808,15871460282120150,25911733890462533,79672644965400964]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3582 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab205 FermatRank66Midwindow.lab159) : False:=by
  exact _c.finish FermatRank62Midwindow.lab205 FermatRank66Midwindow.lab159 h 1219767446077951 41 2028833744296681959797758826115017429381751533567070068414871565843770543612359981158239183488221037266468864 1014416872148351480291593228904032413471746535718364698384426129480834588199959244497532851045855454253089671 [3960908214733636,4196684792796112,4476838627443938,4815200140085469,5232013109864977,5758139597365519,6443072520820740,7371493446497197,8701306067649919,10764604120117492,14399334374245385,22504801052259925]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3580 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab205 FermatRank62Midwindow.lab1017) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3581 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3582 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3585 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab25 FermatRank64Midwindow.lab452) : False:=by
  exact _c.finish FermatRank66Midwindow.lab25 FermatRank64Midwindow.lab452 h 1219767446077951 40 68076363912308402645660632283276176513004783873971970049862155744838321329243967347295417922091035595927195377205248 34038181956154536572314524054538155214252559137913677315577008671804858016526542520233223502288100163630887126273471 [4061236011930142,4319228708331421,4628749063406399,5006946751366273,5479531564579245,6086875791779963,6896205015937146,8028377733273673,9724696733223813,12546733337243499,18171529394410567]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3586 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab92 FermatRank66Midwindow.lab181) : False:=by
  exact _c.finish FermatRank64Midwindow.lab92 FermatRank66Midwindow.lab181 h 1219767446077951 41 8509545489038550330707579035409522064125597984246496256232769468104790166155495918411927240261379449490899422150656 4254772744519324629447487152656926361344557879766990024061663471527422228790302762363136425686012162963260561029511 [3526713409360073,3701740960587178,3905507551277831,4145724582925005,4433133336390244,4783155147920820,5218751913195184,5775676827163310,6512822539179301,7534554493148301,9045098064387434,11505527665379506]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3584 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab92 FermatRank64Midwindow.lab452) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3585 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3586 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3588 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab5 FermatRank64Midwindow.lab614) : False:=by
  exact _c.finish FermatRank68Midwindow.lab5 FermatRank64Midwindow.lab614 h 828652498124287 41 126802109018542622487359926632188589336359470847941879275929472865235658975772498822389948968013814829154304 63401054509272160940728733908698816463836566129359400153508334667671205896164624544975274792440208009301439 [3059258871901737,3279989695021186,3549203217737673,3884843700274063,4314956948926241,4885962745280393,5680648965575057,6862462960033594,8805374980421813,12593801952076068,23235698972864070,235524116147765145]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3589 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab119 FermatRank68Midwindow.lab270) : False:=by
  exact _c.finish FermatRank62Midwindow.lab119 FermatRank68Midwindow.lab270 h 828652498124287 42 15850263627317827810919990829023573667044933855992734909491184108154457371971562352798743621001726853644288 7925131813659034195292085987771983045254940036448129443534145539925931391346551578019325745713484126353799 [2767112817341477,2934546001488409,3133637504808942,3374303777500941,3671085662436050,4046199786178215,4535373424330295,5199956210178516,6154907321768736,7643721141443329,10287766578938761,16283975708920775,43045712302679462]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3587 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab119 FermatRank64Midwindow.lab614) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3588 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3589 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3583 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab119 FermatRank62Midwindow.lab1305) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3584 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3587 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3579 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab119 FermatRank62Midwindow.lab1311) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3580 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3583 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3593 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab9 FermatRank62Midwindow.lab1029) : False:=by
  exact _c.finish FermatRank68Midwindow.lab9 FermatRank62Midwindow.lab1029 h 1219767446077951 40 259690719269975290854113129742722230960864196296584968757103560428002629582382077588254615486492292770108014592 129845359634988948788950458201924410356232320501637469299740483833729500445518836967454574307829562617958529311 [3984936501315749,4230865211609649,4524809134638774,4882351245252430,5326635597879299,5893586339552610,6642141964189725,7676199724504893,9197585775225841,11657003774800168,16308628405058585]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3594 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab270 FermatRank68Midwindow.lab189) : False:=by
  exact _c.finish FermatRank62Midwindow.lab270 FermatRank68Midwindow.lab189 h 1219767446077951 41 32461339908746911356764141217840278870108024537073121094637945053500328697797759698531826935811536596263501824 16230669954373647429750443497473683661269735625378774259987333753340903296503630487368963932459720971420606951 [3470418353600691,3638245864127779,3833119425059668,4062149868342944,4335180202719069,4666237277642685,5076019055431401,5596395732949036,6279123752790690,7214223258260867,8573356051312521,10729517203131975]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3592 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab270 FermatRank62Midwindow.lab1029) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3593 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3594 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3597 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab41 lab372) : False:=by
  exact _c.finish lab41 lab372 h 1219767446077951 40 64922679817493822713528282435680557740216049074146242189275890107000657395595519397063653871623073192527003648 32461339908747324618697402771185924379526070562738467529031141501326549472125030080827076811411623752526882847 [3141962740439734,3274265770986989,3426127623309007,3602231649606926,3808886134342403,4054795959921716,4352320170611500,4719614238114179,5184479599122917,5791750973991598,6618700697400035]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3598 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab6 lab268) : False:=by
  exact _c.finish FermatRank68Midwindow.lab6 lab268 h 980756872896511 41 507208436074170489949439706528754357345437883391767517103717891460942635903089995289559795872055259316617216 253604218037088824915942448448428558587972243311763987986849336680019869661128356619996799639610477555205121 [2904453535129007,3054220354619979,3229275773107377,3436615504051351,3686077714663155,3991949910302048,4375804854366037,4871822461054821,5537575071754302,6478170180996289,7908070920784396,10343311455500420]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3596 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab6 FermatRank62Midwindow.lab1683) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3597 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3598 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3600 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab30 lab361) : False:=by
  exact _c.finish lab30 lab361 h 1219767446077951 41 8115334977186727839191035304460069717527006134268280273659486263375082174449439924632956733952884149065875456 4057667488593422785120084401975934880483114957499107930267639323869651161291896294677862354157628268173777127 [2826176582248643,2922394963548249,3030874017044470,3154116695527163,3295356983730906,3458847809345406,3650296658143358,3877545563198559,4151671903398511,4488848770625105,4913655830883735,5465357150751132]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3601 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab175 lab257) : False:=by
  exact _c.finish FermatRank62Midwindow.lab175 lab257 h 980756872896511 42 63401054509271311243679963316094294668179735423970939637964736432617829487886249411194974484006907414577152 31700527254636159425296783052832317364701754393549408665450137441550172636374344272711765657414300145007161 [2642741185516678,2756679004482574,2887388705486796,3038867792400131,3216493793111842,3427676027977355,3682915295873899,3997604015542400,4395250010144570,4913636893350315,5617600504139648,6628518338848984,8203129379586063]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3599 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab175 FermatRank68Midwindow.lab412) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3600 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3601 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3595 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab175 FermatRank62Midwindow.lab1683) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3596 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3599 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3591 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab175 FermatRank62Midwindow.lab1687) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3592 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3595 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3591
