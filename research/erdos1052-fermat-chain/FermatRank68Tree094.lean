import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Extra0243
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Tree093

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3060 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab131 FermatRank62Midwindow.lab131) : False:=by
  exact _c.finish FermatRank62Midwindow.lab131 FermatRank62Midwindow.lab131 h 3000000000000001 39 531846593064909395669223689713095129007849874015406016014548091756549385384718494900745452516336215593181213884416 265923296532456166812412517174567040178531560487422657042180068320199484355206871419337831929581475269139841138681 [7060017217427801,7320739392678470,7617245076139382,7957443858300427,8351761863602360,8814229069392867,9364183706970682,10029045007303564,10849026694637365,11885585322135488]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3058 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab131 FermatRank64Midwindow.lab362) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3059 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3060 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3054 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab131 FermatRank62Midwindow.lab1011) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3055 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3058 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3046 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab131 FermatRank62Midwindow.lab1040) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3047 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3054 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3065 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1049 FermatRank62Midwindow.lab1049) : False:=by
  exact _c.completeState row3065 (by simpa only [same3065] using h) (close3065)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3066 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab141 FermatRank64Midwindow.lab141) : False:=by
  exact _c.completeState row3066 (by simpa only [same3066] using h) (close3066)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3064 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab141 FermatRank62Midwindow.lab1049) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3065 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3066 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3068 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab430 FermatRank64Midwindow.lab430) : False:=by
  exact _c.finish FermatRank64Midwindow.lab430 FermatRank64Midwindow.lab430 h 3000000000000001 37 5572541056858969160196324201239301532965587578771027347934621374299820666063983542930515973442351494035596414701119573440313672853507538944 2786270528429491864783667640227030362808414555075708565929435170995495939570105982253254543990224513280500245655025744055202781486662475879 [14151881982207101,15781445064297156,17968745366987586,21059239409580069,25757908454781537,33761450000815246,50448071976563453,106700840333016319]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3069 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab448 FermatRank62Midwindow.lab448) : False:=by
  exact _c.finish FermatRank62Midwindow.lab448 FermatRank62Midwindow.lab448 h 3000000000000001 38 4568527447405612519204879562052390404051232272347778077888272628627173608072532627530088969156769903426237108470295688118272 2284263723702814104498825572007635306775392803258384321172185845313831142155311735456092700886597223675773607645760629330329 [11064776031704707,11931679867889658,13007401599357598,14377721958633263,16182860014964091,18668801381178701,22310197823604334,28156520119683778,39080055781225609]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3067 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab448 FermatRank64Midwindow.lab430) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3068 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3069 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3063 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab448 FermatRank62Midwindow.lab1049) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3064 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3067 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3072 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1025 FermatRank62Midwindow.lab1025) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1025 FermatRank62Midwindow.lab1025 h 3000000000000001 37 83037332547589676979129377025951467945658975523278524695852717374262521655320875986375152668987981886202043513970368704800511492096 41518666273795020792929805711188583249215259778007045194062032038778902271618572362941867827609837694574521150438813267043144608671 [8426562236757603,8872362488916673,9397964934169742,10026903952674644,10792976794039943,11746522380746481,12965952412625186,14580491082402131]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3073 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab126 FermatRank64Midwindow.lab126) : False:=by
  exact _c.finish FermatRank64Midwindow.lab126 FermatRank64Midwindow.lab126 h 3000000000000001 38 68076363912308402645660632283276176513004783873971970049862155744838321329243967347295417922091035595927195377205248 34038181956154378685775825942360550456256653130412682636796024981435695184384088315490216615708122299866213439706721 [7292678358583038,7586052066070466,7922467321903725,8312146058552439,8768825280637468,9311410109292729,9966656534363900,10773718890351732,11792272337340092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3071 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab126 FermatRank62Midwindow.lab1025) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3072 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3073 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3075 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab373 FermatRank64Midwindow.lab373) : False:=by
  exact _c.finish FermatRank64Midwindow.lab373 FermatRank64Midwindow.lab373 h 3000000000000001 38 10379666568448709622391172128243933493207371940409815586981589671782815206915109498296894083623497735775255439246296088100063936512 5189833284224386818006573933977765749398808813824739898168221311165803269145469441634052318970600534370243927407080597968137412711 [6161615565989001,6342262371737388,6544803582326477,6773476375869187,7033686674918914,7332441962165405,7678991820392413,8085802619510668,8570089080570736]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3076 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab248 FermatRank62Midwindow.lab248) : False:=by
  exact _c.finish FermatRank62Midwindow.lab248 FermatRank62Midwindow.lab248 h 3000000000000001 39 8509545489038550330707579035409522064125597984246496256232769468104790166155495918411927240261379449490899422150656 4254772744519304893630149888599668313686555026411615880511381873413319919616077162121655350446248405737177230692761 [5581761116075101,5711100566716710,5854082608865368,6012985928931244,6190626603675447,6390526443702591,6617148849313849,6876236028892156,7175302323343079,7524374994408153]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3074 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab248 FermatRank64Midwindow.lab373) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3075 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3076 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3070 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab248 FermatRank62Midwindow.lab1025) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n3071 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3074 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3062 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab248 FermatRank62Midwindow.lab1049) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3063 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3070 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3082 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab386 FermatRank66Midwindow.lab386) : False:=by
  exact _c.finish FermatRank66Midwindow.lab386 FermatRank66Midwindow.lab386 h 3000000000000001 35 22290164227435876640785296804957206131862350315084109391738485497199282664255934171722063893769405976142385658804478293761254691414030155776 11145082113717969956520500368005513390170083928592316807513093870504844471873970420941950402421478261943312211027782181872079977779139481437 [12330139636728447,13571556469559150,15194026230076482,17404803649102362,20594728615981532]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3083 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab249 lab249) : False:=by
  exact _c.finish lab249 lab249 h 3000000000000001 36 11145082113717938320392648402478603065931175157542054695869242748599641332127967085861031946884702988071192829402239146880627345707015077888 5572541056858988838239524089605611011855723217327221401776294071961715716419462284177646460597161615288710152425825465951777462835730389663 [10194686331822956,10944620743951462,11869085263523171,13037030019326365,14559232680498447,16625686174768251,19591819301357913]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3081 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab249 FermatRank66Midwindow.lab386) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3082 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3083 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3085 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab371 lab371) : False:=by
  exact _c.finish lab371 lab371 h 3000000000000001 36 18274109789622450076819518248209561616204929089391112311553090514508694432290130510120355876627079613704948433881182752473088 9137054894811258465423144240371302607701255636739952993772206144520524636712145050135730531390446643622669287659240815834787 [9840363912369947,10526100666025710,11364644367426002,12413475784617732,13763038603547445,15564322518671335]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3086 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab70 FermatRank66Midwindow.lab70) : False:=by
  exact _c.finish FermatRank66Midwindow.lab70 FermatRank66Midwindow.lab70 h 3000000000000001 37 9137054894811225038409759124104780808102464544695556155776545257254347216145065255060177938313539806852474216940591376236544 4568527447405632397232224246956138145353688421652430323689803962680745135843324941542605686230925988691555259527175512041313 [8503636332868112,8960246891610089,9499477675286725,10145983490903956,10935312398669285,11920668986241745,13185430977549920,14868072364654414]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3084 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab70 lab371) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3085 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3086 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3080 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab70 FermatRank66Midwindow.lab386) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3081 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3084 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3089 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab289 FermatRank66Midwindow.lab289) : False:=by
  exact _c.finish FermatRank66Midwindow.lab289 FermatRank66Midwindow.lab289 h 3000000000000001 36 713285255277948052505129497758630596219595210082691500535631535910377045256189893495106044600620991236556341081743305400360150125248964984832 356642627638975416084474330432993139838616171172254074251093658624623636399951520602778870558116818332423233649696350482937805033986252678759 [9237904603060007,9821379137641847,10525269886902287,11391142860055600,12482182170445685,13899344738873943,15814546951211265]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3090 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab127 lab127) : False:=by
  exact _c.finish lab127 lab127 h 3000000000000001 37 584771513267918402458224583942705971718557730860515593969698896464278221833284176323851388052066547638558349884197848079138816 292385756633960580358938739240162920511412165819900873558209853741159460400105152097271395655022601553934705383148572948237209 [7844274547614665,8212647891594015,8641656586704134,9147614421546769,9753263980147873,10491289472882471,11410415558408486,12586623737395415]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3088 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab127 FermatRank66Midwindow.lab289) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3089 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3090 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3092 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab220 lab220) : False:=by
  exact _c.finish lab220 lab220 h 3000000000000001 37 87070954013421393128067565644364086452587305918297302311478458973434697907249742858289312085036742094306193979704993335004901138336055296 43535477006710910610922436725088434729664732213979276545435846448283614667065753371804601401328176436897017548825736062369159458812903809 [7525513028376048,7854645438227654,8235407170136713,8680980375031370,9209452270093908,9846330602508949,10628784037142810,11613165499149582]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3093 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 FermatRank64Midwindow.lab133) : False:=by
  exact _c.finish FermatRank64Midwindow.lab133 FermatRank64Midwindow.lab133 h 3000000000000001 38 71383241365712695612576243157068600063300504255434032467004259822299587626133322305157640143074529741034954819848370126848 35691620682856552549011941410133686159061012720447952947634419871263365397014295113219425994549463456656222585330357189759 [6624321297698678,6847916333857769,7100913760182984,7389521279182649,7721826389484574,8108566206608265,8564309345189232,9109332392043905,9772718928823954]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3091 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab133 lab220) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3092 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3093 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n3091
