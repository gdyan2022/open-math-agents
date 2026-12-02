import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets10
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Sets05
import FermatRank62Sets11
import FermatRank62Sets15
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Links0053
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets05
import FermatRank70Sets06
import FermatRank70Tree053

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1781 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab99 FermatRank68Midwindow.lab298) : False:=by
  exact _c.finish lab99 FermatRank68Midwindow.lab298 h 1219767446077951 42 27905468428101428645541138319460335427105520464736403117339750495863202791172420984311329456874586112 13952734214050857586331002610647337611577043550886337728726026073055299883098605745644262360753803951 [4090466795723346,4339566470619629,4636004149583503,4994690536207222,5437533133270929,5998085711340353,6730473609586445,7728012899398822,9166521762270415,11421368007426696,15462726447032323,24806661543397724,69794073701920741]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1782 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab91 lab243) : False:=by
  exact _c.finish FermatRank68Midwindow.lab91 lab243 h 1219767446077951 43 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738631813089294059962174468756848352629708447661503621160704992770371179866058664913401 [3809558412181638,4012392917828860,4249699637245148,4531082641883129,4870078874392124,5286400889950900,5809911890084147,6488124722633463,7401501505844619,8698006135154808,10682676705390188,14101357808360752,21387325248477782,47647166474178325]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1780 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab91 FermatRank68Midwindow.lab298) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1781 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1782 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1784 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab85 lab259) : False:=by
  exact _c.finish lab85 lab259 h 1219767446077951 43 54502868023635602823322535780195967631065469657688287338554200187232817951508634734983065345458176 27251434011818114109746783875659357369537590140894266952781585679728681211548308426204763729646127 [3747421928006253,3941912408217135,4168827996019952,4437014886988311,4758859068554101,5152253682256383,5644042592458499,6276417151024299,7119713685554533,8300579380032721,10072426209542979,13026967264945706,18941541768350988,36729327169634790]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1786 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab170 lab489) : False:=by
  exact _c.finish lab170 lab489 h 2887385612654527 43 8115334977186727839191035304460069717527006134268280273659486263375082174449439924632956733952884149065875456 4057667488593411290216007984398693966399585168435087801990973130052214104706957111030614326500478992898945927 [3683289351152284,3707622706559938,3733490885486928,3761043829938806,3790451670459381,3821908242275521,3855635362832422,3891888070272504,3930961084508572,3973196837258484,4018995534284587,4068827876278744,4123251295690975,4182930897989110]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1788 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab475 lab475) : False:=by
  exact _c.finish lab475 lab475 h 3000000000000001 43 27905894231757863298688195526771118208102638163718103807084582950552165547562667145520196512072597504 13952947115879101147539498666644136844954711191463994445576179203890317279185895458306496400966349849 [3539723385040853,3554951085306059,3571062998204839,3588138440670699,3606266508714101,3625547632444792,3646095437567657,3668038986214075,3691525490463911,3716723619127004,3743827554828865,3773062007823625,3804688460516422,3839013010172624]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1789 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank60Midwindow.lab331) : False:=by
  exact _c.completeState row1789 (by simpa only [same1789] using h) (close1789)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1787 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 lab475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887385612654527∈X
  · exact n1788 _c _card _cover (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1789 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1785 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 lab489) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1786 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1787 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1783 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank68Midwindow.lab465) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1784 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1785 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1779 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank66Midwindow.lab440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1780 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1783 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1775 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1928) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1776 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1779 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1759 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1930) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1760 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1775 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1747 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank60Midwindow.lab1442) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1748 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1759 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1793 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab959 FermatRank62Midwindow.lab959) : False:=by
  exact _c.finish FermatRank62Midwindow.lab959 FermatRank62Midwindow.lab959 h 3000000000000001 42 69710196646203804309156487458074804749316898686947297331058847482714441041145822563630507952221220450229448066258173952 34855098323102211329026409070129127274864985686454159722134677967230748719085360485458973220639735619176324613301633337 [4734913050729914,4802654415144380,4875900782421360,4955351619864754,5041830134965522,5136311904599699,5239961838443351,5354182451465694,5480677699126707,5621538561182319,5779359539213409,5957399929791640,6159811325130191]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1794 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab408) : False:=by
  exact _c.finish FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab408 h 3000000000000001 43 57150399340751725866068251278254766954712105911780153584311809015527839316321118175869602727679152357376 28575199670376139829789258529086227788427291036359125753024439837080830413755010702159988930706109631687 [4437515294234751,4488726508581759,4543721291790669,4602935031902982,4666872583644444,4736122698369782,4811376206866513,4893449145304623,4983312466548159,5082130633629567,5191312355695559,5312578170120383,5448051778867638,5600385486107753]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1792 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab959) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1793 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1794 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1796 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab93 FermatRank62Midwindow.lab1205) : False:=by
  exact _c.finish FermatRank68Midwindow.lab93 FermatRank62Midwindow.lab1205 h 1219767446077951 43 54502868023635602823322535780195967631065469657688287338554200187232817951508634734983065345458176 27251434011818129411267933923486221527401746421410160424363255238722057938582060298270008110334279 [3572600816260456,3744576709577770,3943675611341102,4176863343197419,4453714360229358,4787759021171264,5198762024678197,5716780600184389,6389867135901557,7299906693878643,8598753907828492,10603269829417010,14103034092167985,21766256905859595]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1798 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab186 FermatRank68Midwindow.lab186) : False:=by
  exact _c.finish FermatRank68Midwindow.lab186 FermatRank68Midwindow.lab186 h 3000000000000001 43 129845359634987645427056564871361115480432098148292484378551780214001314791191038794127307743246146385054007296 64922679817494629247947009794349475214055679798041033905719772914494265275529862900163929384569042574359429433 [3461321882031135,3474041336695406,3487482073800818,3501707236345960,3516787559141796,3532802545143854,3549841867502987,3568007049534279,3587413489071296,3608192912482704,3630496368646389,3654497906765570,3680399127464357,3708434859046059]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1799 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank60Midwindow.lab361) : False:=by
  exact _c.completeState row1799 (by simpa only [same1799] using h) (close1799)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1797 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank68Midwindow.lab186) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1798 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1799 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1795 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank62Midwindow.lab1205) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1796 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1797 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1791 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank60Midwindow.lab859) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1792 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1795 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1802 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab51 FermatRank66Midwindow.lab369) : False:=by
  exact _c.finish FermatRank66Midwindow.lab51 FermatRank66Midwindow.lab369 h 1219767446077951 43 14287599835187931466517062819563691738678026477945038396077952253881959829080279543967400681919788089344 7143799917594054196376421891760728767411219623663886778378778874025232749740783188918371956393526240199 [3472445961455255,3632157987459221,3816244919970104,4030747814279339,4283883775508285,4587122717741576,4956973713456981,5418093809356344,6009022299609510,6793550993047387,7885459140771322,9509405016838454,12179496535017324,17386942013370789]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1804 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab87 lab260) : False:=by
  exact _c.finish lab87 lab260 h 1219767446077951 43 914406389452027613857092020452076271275393694588482457348988944248445429061137890813913643642866437718016 457203194726019635783882627367644436138893017735733949440526182777062676098267822081234641610339076425807 [3372829867592605,3520799141200863,3690607705372771,3887475799865429,4118431423861811,4393167033905552,4725434439675191,5135418489277233,5653996942097559,6330902074477904,7251704466662058,8577189350665890,10649270663035501,14346042339311946]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1806 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab177 lab490) : False:=by
  exact _c.finish lab177 lab490 h 2887385612654527 43 136152727824616805291321264566552353026009567747943940099724311489676642658487934694590835844182071191854390754410496 68076363912309284148158620204011661050612104901516519256349052887158934127706521051575123195884274500496405141757607 [3320788829198997,3332699444584304,3345283204686584,3358598834509140,3372712094522045,3387696866785308,3403636448690995,3420625102150189,3438769919069900,3458193081111695,3479034614505203,3501455771240810,3525643209347494,3551814201614534]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1808 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab477 lab477) : False:=by
  exact _c.finish lab477 lab477 h 3000000000000001 43 468183215199355732260564373002872832738870910642541990681880378431331000659217140236495769245488576005668864 234091607599681008160500728552731505376264237755341635482874134631432340719350927298210886970834749138294009 [3203641730555038,3208827851640444,3214285024292337,3220035068399454,3226102210455360,3232513424759436,3239298834361206,3246492184319264,3254131402962865,3262259270858273,3270924222389551,3280181311672483,3290093383497355,3300732501936314]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1809 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 FermatRank60Midwindow.lab403) : False:=by
  exact _c.completeState row1809 (by simpa only [same1809] using h) (close1809)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1807 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 lab477) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887385612654527∈X
  · exact n1808 _c _card _cover (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1809 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1805 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 lab490) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1806 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1807 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1803 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 FermatRank66Midwindow.lab437) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1804 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1805 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1801 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab403 FermatRank60Midwindow.lab1415) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1802 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1803 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n1801
