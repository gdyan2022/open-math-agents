import BinaryChildSieveSets32
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Sets24
import FermatRank62Sets25
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank64Tree083
import FermatRank64Tree087
import FermatRank64Tree091
import FermatRank64Tree092

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3025 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab278 FermatRank62Midwindow.lab1461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n3026 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3029 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3033 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab192 lab787) : False:=by
  exact c.finish lab192 lab787 h 1219767446077951 36 28576071722917423234470754222468730843819103083368646393826598637974019898290851823686829981432840978432 14288035861458809301680038653341724908090527962660664987859201423980935579872529682433113533997801444429 [5265621284890426,5816879639054602,6542055560714507,7538868245226638,8995115063191101,11323547146449177,15642682383684165]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3034 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab354 lab686) : False:=by
  exact c.finish FermatRank60Midwindow.lab354 lab686 h 980756872896511 37 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647102310234290602884500191976813222967623444654788967307188228103028233240410103636259347 [4500035675638484,4998239268117478,5660759736069011,6584942410608958,7963946441349554,10243102152514272,14730809465698799,27654556147897366]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3032 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab354 FermatRank62Midwindow.lab1764) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3033 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3034 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3024 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab354 FermatRank60Midwindow.lab1180) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3025 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3032 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3036 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab252 FermatRank62Midwindow.lab1460) : False:=by
  exact c.finish FermatRank62Midwindow.lab252 FermatRank62Midwindow.lab1460 h 1219767446077951 37 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682354974059488348798038906071928803961390148410924810118387365509281813712015516683806941613 [4124488666370520,4416646516735630,4774147248741413,5221672456629724,5798124722792530,6568593511710498,7650847772602838,9282149061799417]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3037 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab280 FermatRank62Midwindow.lab1763) : False:=by
  exact c.finish FermatRank60Midwindow.lab280 FermatRank62Midwindow.lab1763 h 721835618979967 38 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238988785531819300836612882918267842808762127668038790972480485832459201986519405219281843 [2912042395297224,3172179850801977,3502440689987063,3935595804254015,4528603828251292,5389976424619148,6755160968368910,9248867170123995,15256268129027602]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3035 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab280 FermatRank60Midwindow.lab1179) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3036 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3037 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3023 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab280 FermatRank60Midwindow.lab1180) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n3024 c card cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3035 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3041 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab452 FermatRank62Midwindow.lab1466) : False:=by
  exact c.finish FermatRank62Midwindow.lab452 FermatRank62Midwindow.lab1466 h 1219767446077951 36 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863440178675325206900599688278812668911710222689053901277031359293590095582492717340012627014200551757 [6644396970013005,7611557419534988,8998417622214648,11153872514476906,14961763631353504,23503421760851172,60104764787237812]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3042 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1475) : False:=by
  exact c.finish FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1475 h 828652498124287 37 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670588743519506662915823859699427919741362795346417885164499594679949205999958572444370299213 [4124483894095858,4636760741932158,5337593311807317,6354565382994364,7963886509880708,10895742457590980,17917537100870254,57320821808708731]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3040 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab277 FermatRank62Midwindow.lab1476) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3041 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3042 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3045 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab197 lab788) : False:=by
  exact c.finish lab197 lab788 h 1219767446077951 36 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965860206061591125741761235311704139104996106664841930219554563009535010060780879401079159395991168589 [4438311065408052,4800198508577833,5253775335032087,5838942521615500,6622681150491721,7726720348513065,9397839394506294]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3046 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 lab875) : False:=by
  exact c.finish FermatRank62Midwindow.lab406 lab875 h 980756872896511 37 936380718216558124547137674361855372290264369835823805032909984169132684027194632558570044831591333181259776 468190359108283508466954089278475465101828290192260603237460363291703280338381159918107267894493294313054227 [3896151558424461,4246820587425533,4693381952971544,5281398815634094,6090732276549618,7275295055852761,9174783430190775,12716144475537096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3044 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab406 FermatRank62Midwindow.lab1999) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n3045 c card cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3046 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3047 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank62Midwindow.lab2001) : False:=by
  exact c.finish FermatRank60Midwindow.lab332 FermatRank62Midwindow.lab2001 h 721835618979967 38 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309747196392006730905079299017337211871355510832266693873034444259946743738973210050535443 [2912040078975537,3172177027866690,3502437153060289,3935591210794902,4528597567354139,5389967286717413,6755146166794831,9248838528247069,15256187598506940]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3043 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank62Midwindow.lab2002) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3044 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3047 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3039 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab332 FermatRank60Midwindow.lab1550) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3040 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3043 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3050 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab409 FermatRank62Midwindow.lab1465) : False:=by
  exact c.finish FermatRank62Midwindow.lab409 FermatRank62Midwindow.lab1465 h 1219767446077951 37 14982091491464929992754202789789685956644229917373180880526559746706122944435114120937120717305461330900156416 7491045745732541743657274831574310321973690648916310106705347438618882056407193033747577282800624136659465133 [3611446450815543,3819477068625347,4067144780213986,4366970827143300,4737371043761521,5206587281786965,5820249649553244,6657193322856792]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3051 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank62Midwindow.lab1474) : False:=by
  exact c.finish FermatRank60Midwindow.lab362 FermatRank62Midwindow.lab1474 h 828652498124287 38 27906320041911546127412845920379619964667092854852193743971287732396503806924659984069169903743008768 13953160020955965588332574094155809537746119748347187010746345712002677548540361639873406573573370797 [2754037711415151,2938573235634237,3162231447943608,3438928932639633,3790070666394528,4250369695766096,4880093038554182,5793879677371964,7239914962767932]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3049 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank60Midwindow.lab946) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3050 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3051 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3053 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 FermatRank62Midwindow.lab1998) : False:=by
  exact c.finish FermatRank62Midwindow.lab282 FermatRank62Midwindow.lab1998 h 721835618979967 38 29261897444267441392098052323807980384070761557369493907278437005285396375849832267455313900987229161914368 14630948722133930264696538172917294007098390899907963266646714214410268542054743319814978267739808400304563 [2652954332824162,2859727198040999,3116089903746059,3442312644879857,3871455747321038,4461346962891756,5323119817546589,6701028836618295,9256978362371986]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3054 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank62Midwindow.lab2000) : False:=by
  exact c.finish FermatRank56Midwindow.set348 FermatRank62Midwindow.lab2000 h 721835618979967 39 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929731436758005024984922021298284555099374298877604241243875237827189299690257440991667 [2181650426356367,2304284739513755,2449412911695565,2623848645817502,2837466674908368,3105139190554297,3450355194401286,3912518174618850,4563172781207665,5547171292326015]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3052 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1546) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n3053 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3054 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3048 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1548) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n3049 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3052 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3038 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1550) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n3039 c card cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3048 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3022 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1552) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n3023 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3038 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2996 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank60Midwindow.lab1554) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2997 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3022 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2974 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatRank58Midwindow.lab105) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n2975 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2996 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2834 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1297) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2835 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2974 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2730 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2731 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2834 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2642 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1299) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n2643 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2730 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n2642
