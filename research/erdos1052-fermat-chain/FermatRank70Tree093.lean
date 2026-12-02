import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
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
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Tree092

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3003 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab71 FermatRank62Midwindow.lab1630) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3004 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3011 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2995 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab71 FermatRank60Midwindow.lab1076) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n2996 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3003 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3029 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab940 FermatRank62Midwindow.lab940) : False:=by
  exact _c.finish FermatRank62Midwindow.lab940 FermatRank62Midwindow.lab940 h 3000000000000001 40 1805176796484772214183685209690286595163809906896332707241393160009504656678467920059850110186192287096181577808821304667643783938048 902588398242393065934191587422587333499994790999960918344600501622024119006305759072228818836533003548541051919367601752905909210591 [5188152586180410,5287031488964990,5395269660947840,5514261952454443,5645694876748664,5791627048269086,5954597796003262,6137776179563874,6345169101027505,6581917789354960,6854729772850447]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3030 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab383 FermatRank62Midwindow.lab383) : False:=by
  exact _c.finish FermatRank62Midwindow.lab383 FermatRank62Midwindow.lab383 h 3000000000000001 41 1479935214117370619163751592027021379501646034519124554139444022156028843766470842205577418807898826433566131171098624 739967607058691621284963787147835655000776151109869361597501656078905771529583004853964838495256570753731451013444641 [4806733058646210,4880210031961895,4959916743229551,5046680547642313,5141482091633277,5245492539174366,5360122200218688,5487084854930501,5628484020212197,5786930417380578,5965704651292355,6168986793828099]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3028 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab383 FermatRank62Midwindow.lab940) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3029 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3030 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3031 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab104 FermatRank62Midwindow.lab770) : False:=by
  exact _c.finish FermatRank62Midwindow.lab104 FermatRank62Midwindow.lab770 h 1219767446077951 42 2756594147751798143915369346788192874755051051302113671115495305799001536828411449129837413891961474779185152 1378297073875915725125032437878692059749785733142453326206384826481928104645824456146343352344202650611495969 [3476124144669655,3640369195628575,3830402962782467,4052816673469751,4316656903734950,4634686316105807,5025510115732349,5517351402440907,6155188494912455,7015355804015419,8238635619432249,10116470346395487,13366116129855354]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3027 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab104 FermatRank62Midwindow.lab940) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3028 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3031 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3034 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab431 FermatRank62Midwindow.lab978) : False:=by
  exact _c.finish FermatRank62Midwindow.lab431 FermatRank62Midwindow.lab978 h 1219767446077951 41 23678963425877929906620025472432342072026336552305992866231104354496461500263533475289238700926381222937058098737577984 11839481712939083261440188284437092998970949627926512008601669117962583714765797222740306833644083812225940247618211521 [4103004159648431,4360694999829014,4668969278513560,5044341801614374,5511394451956584,6108387098132159,6898308291432686,7992704428623116,9609642056689368,12240733144951604,17276026540130572,30782942934077122]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3035 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab230 FermatRank62Midwindow.lab855) : False:=by
  exact _c.finish FermatRank62Midwindow.lab230 FermatRank62Midwindow.lab855 h 1219767446077951 42 44105506364028770302645909548611085996080816820833818737847924892784024589254583186077398622271383596466962432 22052753182014683864655061351860923301656300490837608378273728523009982860168142982150753506362030862658653889 [3100683947089959,3221859560561245,3359723459681976,3517978054023544,3701508420372718,3916895513530703,4173222020683273,4483385987904459,4866339293001428,5351111602969086,5984536090131788,6847369265212404,8091798237527263]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3033 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab230 FermatRank62Midwindow.lab978) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3034 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3035 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3038 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab33 FermatRank62Midwindow.lab1619) : False:=by
  exact _c.finish lab33 FermatRank62Midwindow.lab1619 h 1219767446077951 41 5919740856469482476655006368108085518006584138076498216557776088624115375065883368822309675231595305734264524684394496 2959870428234778786571166133497080787045561321919254060330192530643480169656153241002075011470989610096920144236462017 [3231967083386435,3370991704578215,3530652780058806,3715913504338857,3933467358651497,4192564126561643,4506359052328741,4894217302997762,5385868489517444,6029411714609471,6908095371125921,8179601568712474]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3039 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab322 lab190) : False:=by
  exact _c.finish FermatRank62Midwindow.lab322 lab190 h 1219767446077951 42 46247975441167831848867237250844418109426438578722642316857625692375901367702213818924294337746838326048941599096832 23123987720584241305064607774471303458799845529264423945132196610047649980485106626542814301830552493158215554406431 [2984834964859744,3094035748537991,3217639637131802,3358697380564383,3521186761399164,3710393666153689,3933497969321080,4200505292539253,4525788852849884,4930764536018890,5448806554284828,6134948358902138,7086856024452819]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3037 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab322 FermatRank62Midwindow.lab1619) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3038 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3039 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3041 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab21 FermatRank62Midwindow.lab1581) : False:=by
  exact _c.finish lab21 FermatRank62Midwindow.lab1581 h 1219767446077951 42 11026376591007192575661477387152771499020204205208454684461981223196006147313645796519349655567845899116740608 5513188295503685813701489755443313568137253639350172648037513705933747027546586864721316339482671045816303553 [2586446872491417,2659114812814085,2739944395606702,2830392433942039,2932284386679139,3047938840522613,3180346086550455,3333430357525481,3512445325066352,3724589171382912,3979995959639613,4293402387192036,4687095476690834]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3042 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 lab130) : False:=by
  exact _c.finish FermatRank60Midwindow.lab106 lab130 h 1219767446077951 43 86143567117243691997355292087131027336095345353191052222359228306218798025887857785307419184123796086849536 43071783558622605089338097057964807379036124022997076269074259160956447113549608422655968616025712450050079 [2439875484596731,2499401664741098,2565034033944016,2637762945691912,2718805158811236,2809672457628951,2912266839920135,3029015101126241,3163063247082355,3318564247264780,3501115959359577,3718449367990419,3981551637905919,4306582190602893]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3040 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank62Midwindow.lab1581) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3041 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3042 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3036 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank62Midwindow.lab1619) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3037 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3040 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3032 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank62Midwindow.lab1629) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3033 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3036 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3026 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank62Midwindow.lab1631) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3027 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3032 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2994 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab106 FermatRank60Midwindow.lab1076) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n2995 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3026 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3046 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab203 FermatRank62Midwindow.lab830) : False:=by
  exact _c.finish FermatRank62Midwindow.lab203 FermatRank62Midwindow.lab830 h 1219767446077951 41 129845359634987645427056564871361115480432098148292484378551780214001314791191038794127307743246146385054007296 64922679817494494721049266364398441992470865108967016300066315118340842793672520885482223110990534066150425359 [3961012026502204,4196804245113425,4476978046232461,4815365674968350,5232213825909769,5758389465129472,6443394308336731,7371927044329347,8701928533491965,10765586581049367,14401149084846085,22509381912058415]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3048 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab90 FermatRank64Midwindow.lab409) : False:=by
  exact _c.finish FermatRank64Midwindow.lab90 FermatRank64Midwindow.lab409 h 1219767446077951 41 544610911298467221165285058266209412104038270991775760398897245958706570633951738778363343376728284767417563017641984 272305455649236776210766158511938714676479183819191886394876690537634924105636186335676887581517423030855926134376719 [3526795708656590,3701833898404372,3905613655254762,4145847287189849,4433277436226441,4783327561551149,5218963024910538,5775943007747469,6513171259543448,7535035800424106,9045814090318411,11506724864866477]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3049 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab117 FermatRank64Midwindow.lab581) : False:=by
  exact _c.finish FermatRank62Midwindow.lab117 FermatRank64Midwindow.lab581 h 828652498124287 42 1014416872148340979898879413057508714690875766783535034207435782921885271806179990579119591744110518633234432 507208436074178188361094282237252872019507971516855830794751666714674054622029620866944896704386421302528271 [2767162275929185,2934602983257264,3133704105120140,3374382980832513,3671181878221552,4046319828755996,4535528437269598,5200165803934270,6155209605625343,7644201485617071,10288663924278760,16286296577762452,43062474738782593]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3047 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab117 FermatRank62Midwindow.lab1249) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3048 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3049 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3045 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab117 FermatRank62Midwindow.lab1268) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3046 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3047 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3052 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab269 FermatRank62Midwindow.lab883) : False:=by
  exact _c.finish FermatRank62Midwindow.lab269 FermatRank62Midwindow.lab883 h 1219767446077951 41 2077525754159802326832905037941777847686913570372679750056828483424021036659056620706036923891938342160864116736 1038762877079913435222225179270961222534328030293831937211188662342659417748625702988861958555918697178747258479 [3470498046437373,3638335640968972,3833221632186659,4062267675151093,4335318004838425,4666401365300307,5076218777031827,5596645644780229,6279447895360308,7214664508798420,8573999334378220,10730558347017512]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3054 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab28 FermatRank62Midwindow.lab1597) : False:=by
  exact _c.finish lab28 FermatRank62Midwindow.lab1597 h 1219767446077951 41 519381438539950581708226259485444461921728392593169937514207120856005259164764155176509230972984585540216029184 259690719269979058177234600584621009673512234393720948275297954266611825222817273723467717909885753555247727983 [2826229433145146,2922452887201482,3030937918363883,3154187720520911,3295436607588234,3458937966715082,3650399941435400,3877665534631503,4151813605548508,4489019601358186,4913867129160782,5465627277014935]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3055 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab172 lab168) : False:=by
  exact _c.finish FermatRank62Midwindow.lab172 lab168 h 1219767446077951 42 4057667488593363919595517652230034858763503067134140136829743131687541087224719962316478366976442074532937728 2028833744296714202668597231460651746677514263382853458075329574461156066970257842062348904155158536344763569 [2642786298016765,2720187663996756,2806493449721708,2903334010398424,3012763584863347,3137407631568927,3280676210173857,3447080737906714,3642717680451325,3876031700156076,4159066702210424,4509612091067559,4955092785441655]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3053 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab172 FermatRank62Midwindow.lab1597) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3054 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3055 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3051 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab172 FermatRank62Midwindow.lab1607) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n3052 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3053 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3058 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab100 FermatRank64Midwindow.lab424) : False:=by
  exact _c.finish FermatRank64Midwindow.lab100 FermatRank64Midwindow.lab424 h 1219767446077951 41 8713774580775475538644560932259350593664612335868412166382355935339305130143227820453813494027652556278681008282271744 4356887290387794793394965340767862701676816778952649736409485614068750576652775546300322350332150890276878147948694639 [3132578409350985,3260400517460877,3406529172723036,3575200487381525,3772066784999789,4004842409259262,4284338393312319,4626189629985643,5053883171734874,5604395397311212,6339499770204713,7370740571564846]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3059 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab37 FermatRank64Midwindow.lab590) : False:=by
  exact _c.finish FermatRank64Midwindow.lab37 FermatRank64Midwindow.lab590 h 828652498124287 42 16230669954373455678382070608920139435054012268536560547318972526750164348898879849265913467905768298131750912 8115334977186862886319984433357935369231664115056794032309209409490396378151622524647714638036267870568893551 [2523889783471378,2656437996999023,2811471846634579,2995243368767727,3216559164990733,3488233578667796,3829661193521659,4271662664170801,4866352488464767,5709368304701891,6997295497272743,9208603735361641,13891213705089036]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3059
