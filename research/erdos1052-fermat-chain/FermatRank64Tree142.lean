import BinaryChildSieveSets10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets18
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets10
import FermatRank62Sets15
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
import FermatRank64Tree141

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4602 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab204 FermatRank62Midwindow.lab831) : False:=by
  exact c.finish FermatRank62Midwindow.lab204 FermatRank62Midwindow.lab831 h 1219767446077951 35 34039220726956413037652646499617054559938022227293638292802473741406464729217541887943843155906835577635541547483136 17019610363478392134442544328471984694953329575474274221621190256720396557872315532806506312417756414280286022205381 [3209247017299706,3370956965008468,3561281139424543,3788551544206203,4064682775146313,4407329489343176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4604 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab91 lab410) : False:=by
  exact c.finish lab91 lab410 h 1219767446077951 35 142770839651956191029478645823929810408966286380026616266054586823476100639616052810770413124192664090619062454774707257344 71385419825978965016172682896454188545709710383442270687058512740405674590963990758531466175571625520057984762454855303621 [2873473922008887,2992812821149976,3130715424404266,3291878538376124,3482729358344557,3712303193961981]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4605 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 lab582) : False:=by
  exact c.finish FermatRank62Midwindow.lab118 lab582 h 828652498124287 36 265931411929346976856661300778258238749515798650731549162519326104738005697012045999561274655522152950277668339712 132965705964675580390941152185769810487586082228684354257630337693874210894886005415624713123805097472140895502789 [2288169678893125,2409419511088811,2552640322137349,2724398930009479,2934168701531157,3196137721214161,3532558610509799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4603 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 FermatRank62Midwindow.lab1250) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4604 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4605 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4601 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 FermatRank62Midwindow.lab1269) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4602 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4603 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4608 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab49 lab380) : False:=by
  exact c.finish lab49 lab380 h 1219767446077951 35 544627531631302608602442343993872872959008355636698212684839579862503435667480670207101490494509369242168664759730176 272313765815654672539657460790895532296454948946569542941627508560703916553423866038996746002720983604892611502815461 [2829663630954042,2943943952383347,3075688640412626,3229232268433850,3410473213633629,3627648795315682]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4609 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab173 lab776) : False:=by
  exact c.finish FermatRank62Midwindow.lab173 lab776 h 721835618979967 36 1063725647717387907426645203113032954998063194602926196650077304418952022788048183998245098622088611801110673358848 531862823858702701480792445510548364304783597902022632569317523791127494961405567142569900351980778941780414907771 [2188794080880484,2323719958610607,2485979991221909,2684816675192387,2934168701531157,3256087697681165,3687645995429392]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4607 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab173 FermatRank62Midwindow.lab1707) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4608 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4609 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4612 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab101 lab425) : False:=by
  exact c.finish lab101 lab425 h 1219767446077951 35 2284333434431299056471658333182876966543460582080425860256873389175617610233856844972326609987082625449904999276395316117504 1142166717215665111221563949617095026777336775764907555364072752689567646483095020350772873346974152353767528988391473756901 [2565351453368630,2651376775806316,2749152810917419,2861263700437432,2991111241210035,3143266059716083]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4613 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab38 lab591) : False:=by
  exact c.finish lab38 lab591 h 828652498124287 36 4254902590869551629706580812452131819992252778411704786600309217675808091152192735992980394488354447204442693435392 2127451295434812398665814306357214188250619275845919014061820514594009043517324508120884905735645800569235009518309 [2093500959901822,2188964314201943,2300014068492893,2430806754719906,2587121034015122,2777234563981502,3013438620824447]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4611 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab38 lab604) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4612 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4613 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4615 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab80 lab901) : False:=by
  exact c.finish lab80 lab901 h 721835618979967 36 4461588739123630969671207681997806575280196449375831758314205838233628144988001650336575410131020752831845701711709601792 2230794369561855018541436847683142239930938240101038624083997577652425994943363008680312194574584827491645545782723871611 [2031395630944801,2142448408439851,2274081319345313,2432599402815110,2627176157265265,2871694129571260,3188211411141675]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4616 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 lab904) : False:=by
  exact c.finish FermatRank62Midwindow.lab63 lab904 h 721835618979967 37 8310356622792093026770665649320569960922368707835360911328728940773062678031626437486289832985067279696177135616 4155178311396134912837715187524257329915095395546596273214852890199373510559438229679749010001451259826344952699 [1739169116757231,1810030296705669,1891502049682178,1986160442934548,2097488872318696,2230316101261120,2391535192623858,2591338623439996]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4614 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 lab906) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4615 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4616 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4610 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank62Midwindow.lab1970) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4611 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4614 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4606 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank62Midwindow.lab1974) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4607 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4610 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4600 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank60Midwindow.lab1486) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4601 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4606 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4619 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab187 FermatRank62Midwindow.lab816) : False:=by
  exact c.finish FermatRank62Midwindow.lab187 FermatRank62Midwindow.lab816 h 1219767446077951 36 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485464405620298556545148224044279214579429289320024880771659300354186102813701844825273542112305461 [2061311084359197,2102760787849381,2148505181862054,2199248207617862,2255856541292830,2319409504246344,2391268542349537]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4620 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab85 FermatRank62Midwindow.lab1237) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4618 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab85 FermatRank62Midwindow.lab1260) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4619 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4620 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4623 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab45 lab375) : False:=by
  exact c.finish lab45 lab375 h 1219767446077951 36 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767462753563904842948418187643897536356477536645186136186222787098299798339080274189879902118649941 [1901985499786430,1932872904839282,1966689795224563,2003873684934046,2044953775097492,2090576299765582,2141538771582250]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4624 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab147 lab775) : False:=by
  exact c.finish FermatRank62Midwindow.lab147 lab775 h 721835618979967 37 86146196030340020841308652273601638479288092966885915339376997861577894528892673028301877971116785720623104 43073098015171001362099129387297020202443626752226945586798781434216169280240741825468332879721222206423051 [1608273258646230,1665072228176480,1729648373616744,1803716418902132,1889535160662596,1990141849372756,2109719156778426,2254191340878258]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4622 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab147 FermatRank62Midwindow.lab1705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4623 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4624 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4626 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab29 lab599) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4628 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab61 lab899) : False:=by
  exact c.finish lab61 lab899 h 721835618979967 37 361323334594839270774784245465776446680231965483381462251610299638807609334112654053298679981767018815152367599616 180661667297424021931104131158988962994702294087276469742869278208137681744078873202107801312801162444401213038091 [1523860727001424,1572390420040069,1627171328572783,1689494449705959,1761032549312654,1843992546700791,1941347221662084,2057198992450981]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4629 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 lab902) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s439 lab902 h 721835618979967 38 673017156487031412822723845887512800619438226303796213588882795793577301006974008033608421649349888442368 336508578243525072506638219646690362391424027936243017081970932964340550966632010603780005567164661227019 [1365278229190722,1398982271862256,1436412378630373,1478222590622226,1525229534921558,1578466293219563,1639259207998121,1709339891403731,1791012817227532]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4627 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 lab905) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4628 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4629 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4625 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank62Midwindow.lab1968) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4626 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4627 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4621 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank62Midwindow.lab1972) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4622 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4625 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4617 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank62Midwindow.lab1976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4618 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4621 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4599 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank60Midwindow.lab1486) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4600 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4617 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4581 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank60Midwindow.lab1489) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n4582 c card cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4599 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n4581
