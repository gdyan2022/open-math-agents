import BinaryChildSieveSets30
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets09
import FermatRank60Sets17
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets06
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank68Sets00
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets06
import FermatRank70Tree003
import FermatRank70Tree004
import FermatRank70Tree009
import FermatRank70Tree011
import FermatRank70Tree013

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n496 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab30 lab206) : False:=by
  exact _c.finish FermatRank66Midwindow.lab30 lab206 h 1219767446077951 43 15116219981333829946295932153032015011080130790945198790917110933458296826384325423210557502019076096 7558109990667016469205923332031400303308544543814794237684367255219627671125012181854289430314209473 [3202082289102824,3330971702542869,3477787362846419,3646548617980330,3842573477910873,4073049205921062,4347932732567541,4681427029457938,5094514556801823,5619550433806146,6309175227829207,7255167719239540,8633123569906145,10826446026866753]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n494 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab30 FermatRank60Midwindow.lab762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n495 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n496 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n498 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab44 FermatRank66Midwindow.lab232) : False:=by
  exact _c.finish lab44 FermatRank66Midwindow.lab232 h 1219767446077951 43 1458232453923060740623647626434451988589816249649075871037116289848288319391194753946615011764620109021184 729116226961540477053740329141860015183701511746354915334234059368027236220624069009468298819758185439159 [3102087499445533,3220413102093525,3354612845656530,3508110840566889,3685392281415087,3892448982259811,4137469981555364,4431950358868235,4792546899733955,5244341705933343,5826940453815101,6606763905854484,7704365813977299,9363692662162055]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n500 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab149 lab149) : False:=by
  exact _c.finish lab149 lab149 h 3000000000000001 43 144049008132688070367005008081771895386656441174694557895117285446505260147762931172755638905187950556991889342464 72024504066345061431138380381192859818709583650730424890770595039049227982870899542346207055796801201304568136769 [3017842445218575,3018269852476493,3018718238955303,3019189188160929,3019684447075813,3020205947813863,3020755832811305,3021336484245876,3021950558536199,3022601026975160,3023291223808524,3024024903400477,3024806308554973,3025640252618114]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n501 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab228) : False:=by
  exact _c.finish FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab228 h 3000000000000001 44 118095468604170546455436969945562617274063521804259365554039929167642943956127542368832480484524032 59047734302086162983690959965536878083263765400787660563629926642962491041202398512932143697590719 [2920014464263472]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n499 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 lab149) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n500 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n501 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n497 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 FermatRank66Midwindow.lab232) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n498 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n499 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n493 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n494 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n497 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n505 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab51 FermatRank60Midwindow.lab766) : False:=by
  exact _c.finish lab51 FermatRank60Midwindow.lab766 h 1219767446077951 42 2986460065634428396797230338937757672631943679281307383884014161609294478113166856082667544093941983275384832 1493230032817234434338893423658990344189788270855966345758209793467656913538195466804923776461217485324900223 [3099221509648302,3220242122178292,3357920730663111,3515950895138255,3699205281915953,3914246983159373,4170132185738256,4479718191253019,4861891493515762,5345571208876663,5977390984631009,6837715659385744,8077871890230321]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n506 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab23 lab207) : False:=by
  exact _c.finish FermatRank68Midwindow.lab23 lab207 h 1219767446077951 43 241859519701341279140734914448512240177282092655123180654673774935332749222149206771368920032305217536 120929759850672424321335718208928454892262250414758081096182684250141380388672725641528661301128713543 [2913560359989965,3013183342784091,3125257618890267,3252273110048552,3397431041085911,3564917475318914,3760313594528412,3991229726725419,4268319713378408,4606971368983708,5030264463724648,5574463384884329,6300000602208639,7315634943478929]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n504 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab23 FermatRank60Midwindow.lab766) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n505 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n506 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n508 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab45 FermatRank68Midwindow.lab255) : False:=by
  exact _c.finish lab45 FermatRank68Midwindow.lab255 h 1219767446077951 43 23331719262768971849978362022951231817437059994385213936593860637572613110259116063145840188233921744338944 11665859631384663146278798016103959786356126531851786755399921499206312086212285412550761254287723539987969 [2830540084848859,2922426544571544,3025430521323266,3141699631393370,3273972712396438,3425798308083321,3601857774496991,3808456524154927,4054295180578698,4351726242931312,4718894684882712,5183584202546777,5790597516360917,6617144186501830]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n509 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab357 lab172) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n507 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab357 FermatRank68Midwindow.lab255) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n508 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n509 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n503 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab357 FermatRank60Midwindow.lab766) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n504 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n507 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n512 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab35 FermatRank64Midwindow.lab558) : False:=by
  exact _c.finish FermatRank68Midwindow.lab35 FermatRank64Midwindow.lab558 h 828648012613111 43 3869752315221460466251758631176195842836513482481970890474780398965323987554387308341902720516883480576 1934876157610761577105825154698067923986232033017211864533913445475796870168550817335832164434282268503 [2654406840516991,2801365007084538,2974051901568721,3179872423681466,3429374581806299,3738115135320214,4130033098060885,4643974250625462,5347433481156329,6368936437739345,7987170305673870,10940765940327613,18043650198412695,58677306953780152]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n513 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab111 FermatRank68Midwindow.lab258) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n511 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab111 FermatRank64Midwindow.lab558) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n512 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n513 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n516 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab47 FermatRank64Midwindow.lab868) : False:=by
  exact _c.finish lab47 FermatRank64Midwindow.lab868 h 980794302729343 43 93326877051075887399913448091804927269748239977540855746375442550290452441036464252583360752935686977355776 46663438525538772601511915429363595265416184033759652648792369092351555532684234084711241875647389714937513 [2420707071945212,2508387693465411,2607438982963395,2720226175579266,2849819376583924,3000277274207385,3177079884182350,3387810421699194,3643271383162488,3959395723488336,4360702992057006,4886984372462449,5607385069357101,6653593346948094]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n517 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab12 lab497) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n515 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab12 FermatRank64Midwindow.lab868) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n516 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n517 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n518 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank68Midwindow.lab471) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n514 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank64Midwindow.lab868) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n515 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n518 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n510 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1360) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:360917808476671∈X
  · exact n511 _c _card _cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n514 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n502 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1362) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:237438626791711∈X
  · exact n503 _c _card _cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n510 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n492 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1364) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458891050561∈X
  · exact n493 _c _card _cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n502 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n412 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank58Midwindow.lab102) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n413 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n492 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n333 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n412 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1214) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n181 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set800) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:61299643920583∈X
  · exact n159 _c _card _cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n180 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set801) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649354287367∈X
  · exact n157 _c _card _cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n158 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n154 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set802) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:22557363029791∈X
  · exact n155 _c _card _cover (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n156 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n154
