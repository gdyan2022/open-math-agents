import BinaryChildSieveSets10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets01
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
import FermatRank70Sets00
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Tree208

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6742 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1966) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6743 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6746 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6736 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1969) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6737 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6742 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6730 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1973) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6731 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6736 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6720 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank60Midwindow.lab1484) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6721 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6730 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6750 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab204 FermatRank62Midwindow.lab831) : False:=by
  exact _c.finish FermatRank62Midwindow.lab204 FermatRank62Midwindow.lab831 h 1219767446077951 41 34039220726956413037652646499617054559938022227293638292802473741406464729217541887943843155906835577635541547483136 17019610363478392134442544328471984694953329575474274221621190256720396557872315532806506312417756414280286022205381 [3759403648836799,3965831723539374,4208786801138096,4498904958744866,4851395570335921,5288795387211812,5845985389003986,6579983491545457,7590817557433363,9071504817893177,11448826880364250,15890902845983682]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6752 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab91 FermatRank64Midwindow.lab410) : False:=by
  exact _c.finish FermatRank64Midwindow.lab91 FermatRank64Midwindow.lab410 h 1219767446077951 41 142770839651956191029478645823929810408966286380026616266054586823476100639616052810770413124192664090619062454774707257344 71385419825978965016172682896454188545709710383442270687058512740405674590963990758531466175571625520057984762454855303621 [3366069451496125,3520956260176443,3699936410659587,3909105764321647,4156806008346730,4454763832754377,4820001800472601,5278208411252680,5870056934386492,6663997096610967,7784847985998799,9486867810910904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6753 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 FermatRank64Midwindow.lab582) : False:=by
  exact _c.finish FermatRank62Midwindow.lab118 FermatRank64Midwindow.lab582 h 828652498124287 42 265931411929346976856661300778258238749515798650731549162519326104738005697012045999561274655522152950277668339712 132965705964675580390941152185769810487586082228684354257630337693874210894886005415624713123805097472140895502789 [2669531292041979,2822462855846893,3003106261338058,3219744190011202,3484325333068250,3814745022094321,4239070332611758,4803964207048834,5593143727192354,6773270187457804,8730493038325210,12609131471618948,23966308490083709]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6751 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 FermatRank62Midwindow.lab1250) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6752 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6753 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6749 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab118 FermatRank62Midwindow.lab1269) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6750 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6751 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6756 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab49 FermatRank64Midwindow.lab380) : False:=by
  exact _c.finish FermatRank64Midwindow.lab49 FermatRank64Midwindow.lab380 h 1219767446077951 41 544627531631302608602442343993872872959008355636698212684839579862503435667480670207101490494509369242168664759730176 272313765815654672539657460790895532296454948946569542941627508560703916553423866038996746002720983604892611502815461 [3314748824831877,3463463473392173,3634904756851285,3834713318765196,4070564803369170,4353178554378819,4697992322602493,5128079452489288,5679535729487824,6412175858253670,7432845556171427,8952955273516591]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6758 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab29 lab360) : False:=by
  exact _c.finish lab29 lab360 h 1219767446077951 41 136156882907825652150610585998468218239752088909174553171209894965625858916870167551775372623627342310542166189932544 68078441453913851476598619097484627668212554974068446948275672540668636074167249978493216746207911192691205853351397 [2722071951515283,2808549428719554,2905590843346249,3015257826191260,3140185790771676,3283798476364719,3450626535409112,3646794208302300,3880787524511661,4164714298991023,4516467113897281,4963646681280249]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6759 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab173 lab278) : False:=by
  exact _c.finish FermatRank62Midwindow.lab173 lab278 h 980794302729343 42 1063725647717387907426645203113032954998063194602926196650077304418952022788048183998245098622088611801110673358848 531862823858702701480792445510548364304783597902022632569317523791127494961405567142569900351980778941780414907771 [2553593094360565,2657534923736912,2776187380726063,2912911222730106,3072175313949250,3260054358807034,3485021398445444,3759261028234010,4100951597272846,4538467500666083,5118693619709817,5925061356253414,7121777442100778]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab173 FermatRank64Midwindow.lab776) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6758 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6759 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab173 FermatRank62Midwindow.lab1707) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6756 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6757 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6762 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab101 FermatRank64Midwindow.lab425) : False:=by
  exact _c.finish FermatRank64Midwindow.lab101 FermatRank64Midwindow.lab425 h 1219767446077951 41 2284333434431299056471658333182876966543460582080425860256873389175617610233856844972326609987082625449904999276395316117504 1142166717215665111221563949617095026777336775764907555364072752689567646483095020350772873346974152353767528988391473756901 [3005125988231824,3119266795066254,3248998776538768,3397750644269451,3570035997573268,3771919271659299,4011744396105471,4301316894300678,4657906721888514,5107823660950756,5693222655391388,6486146657617879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6763 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab38 FermatRank64Midwindow.lab591) : False:=by
  exact _c.finish FermatRank64Midwindow.lab38 FermatRank64Midwindow.lab591 h 828652498124287 42 4254902590869551629706580812452131819992252778411704786600309217675808091152192735992980394488354447204442693435392 2127451295434812398665814306357214188250619275845919014061820514594009043517324508120884905735645800569235009518309 [2442417786552126,2564215339493705,2705898904109286,2872771619214434,3072206227892957,3314763834429535,3616126344989336,4000628264254320,4508179249736328,5209098803724975,6239896175477335,7905114194047062,11050808483710954]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6761 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab38 FermatRank64Midwindow.lab604) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6762 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6763 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6765 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab80 FermatRank64Midwindow.lab901) : False:=by
  exact _c.finish FermatRank64Midwindow.lab80 FermatRank64Midwindow.lab901 h 721835618979967 42 4461588739123630969671207681997806575280196449375831758314205838233628144988001650336575410131020752831845701711709601792 2230794369561855018541436847683142239930938240101038624083997577652425994943363008680312194574584827491645545782723871611 [2369961569435601,2509725278458112,2675389787465074,2874890203326948,3119771686752503,3427505896585052,3825853693370010,4361747037881811,5121291261457934,6281414569884120,8272502998255428,12485501842003305,27334283759168567]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6766 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank64Midwindow.lab904) : False:=by
  exact _c.finish FermatRank62Midwindow.lab63 FermatRank64Midwindow.lab904 h 721835618979967 43 8310356622792093026770665649320569960922368707835360911328728940773062678031626437486289832985067279696177135616 4155178311396134912837715187524257329915095395546596273214852890199373510559438229679749010001451259826344952699 [2021196541096242,2111702012823281,2215759543913408,2336659344628880,2478850485467550,2648500370247580,2854412971841380,3109606348127995,3434176751291530,3860866124952487,4446865700533850,5301875336662291,6666317913617133,9188681377008639]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6764 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank64Midwindow.lab906) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6765 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6766 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank62Midwindow.lab1970) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6761 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6764 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6754 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank62Midwindow.lab1974) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6755 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6760 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6748 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab63 FermatRank60Midwindow.lab1486) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6749 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6754 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6769 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab187 FermatRank62Midwindow.lab816) : False:=by
  exact _c.finish FermatRank62Midwindow.lab187 FermatRank62Midwindow.lab816 h 1219767446077951 42 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485464405620298556545148224044279214579429289320024880771659300354186102813701844825273542112305461 [2404862931752397,2463234065766418,2527653155131828,2599111518093837,2678829642785236,2768327472810153,2869522250819445,2984867407394736,3117554093543018,3271810999621295,3453363331189607,3670159077654128,3933563701998474]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6770 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab85 FermatRank62Midwindow.lab1237) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6768 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab85 FermatRank62Midwindow.lab1260) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6769 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6770 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6773 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab45 FermatRank64Midwindow.lab375) : False:=by
  exact _c.finish FermatRank64Midwindow.lab45 FermatRank64Midwindow.lab375 h 1219767446077951 42 44106852367534090670750029964084038901395503599045588653761022905127881998793048590490561521211794288959029248 22053426183767462753563904842948418187643897536356477536645186136186222787098299798339080274189879902118649941 [2218983083084168,2264222545668873,2313752700264192,2368214354922054,2428382607928272,2495203970687953,2569846525898700,2653768793017355,2748815980600333,2857357234136661,2982485806691951,3128318592365875,3300457755815734]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6774 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab147 FermatRank64Midwindow.lab775) : False:=by
  exact _c.finish FermatRank62Midwindow.lab147 FermatRank64Midwindow.lab775 h 721835618979967 43 86146196030340020841308652273601638479288092966885915339376997861577894528892673028301877971116785720623104 43073098015171001362099129387297020202443626752226945586798781434216169280240741825468332879721222206423051 [1869074327615889,1942584266205894,2026159523379615,2122019316355449,2233087008055796,2363293446130147,2518051896800057,2705029609053910,2935457267919481,3226471332428367,3605583651024881,4119934330638485,4857596327239515,6004322909477692]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6772 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab147 FermatRank62Midwindow.lab1705) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6773 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6774 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6776 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab29 FermatRank64Midwindow.lab599) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab61 FermatRank64Midwindow.lab899) : False:=by
  exact _c.finish FermatRank64Midwindow.lab61 FermatRank64Midwindow.lab899 h 721835618979967 43 361323334594839270774784245465776446680231965483381462251610299638807609334112654053298679981767018815152367599616 180661667297424021931104131158988962994702294087276469742869278208137681744078873202107801312801162444401213038091 [1770973277325980,1834455490046747,1906114984899545,1987640529065834,2081220285551319,2189741149207190,2317091845209584,2468638790941178,2652001666750678,2878374748076677,3164901583947116,3539232791982708,4049032167544258,4784083451051929]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6779 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s439 FermatRank64Midwindow.lab902) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6779
