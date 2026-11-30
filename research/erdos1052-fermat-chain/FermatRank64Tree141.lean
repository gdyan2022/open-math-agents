import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank60Sets18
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
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets09
import FermatRank64Sets11
import FermatRank64Tree140

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4563 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab72 FermatRank62Midwindow.lab1716) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4564 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4567 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4557 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab72 FermatRank60Midwindow.lab1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4558 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4563 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4572 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab384 FermatRank62Midwindow.lab941) : False:=by
  exact c.finish FermatRank62Midwindow.lab384 FermatRank62Midwindow.lab941 h 1219767446077951 35 387967976341625019588546728932886531434671015361231052965831190071359823631489546584669917860414805525624022024330185539584 193983988170814272099402724410786394467266205382625710890607089603429433721769743485872570886823596586556336580942202124619 [3852590265367026,4113748301378334,4432421649211260,4829961464310390,5339779420049774,6017263712230476]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4573 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab105 FermatRank62Midwindow.lab771) : False:=by
  exact c.finish FermatRank62Midwindow.lab105 FermatRank62Midwindow.lab771 h 1219767446077951 36 722646669189678541549568490931552893360463930966762924503220599277615218668225308106597359963534037630304735199232 361323334594843837004686624334408590534966210483633135851267044492671200507397766144207326183906135334455617239371 [2848660782199728,2961661981887505,3091510384386053,3242277056260420,3419459652388266,3630667298961372,3886741947143829]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4571 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab105 FermatRank62Midwindow.lab941) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4572 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4573 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4576 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab432 FermatRank62Midwindow.lab979) : False:=by
  exact c.finish FermatRank62Midwindow.lab432 FermatRank62Midwindow.lab979 h 1219767446077951 35 6207487621466000313416747662926184502954736245779696847453299041141757178103832745354718685766636888409984352389282968633344 3103743810733032894293979659245449078658931487120644571549814888840515998391440504932594289091496296832129003058713695914539 [3318235947012482,3495085644559819,3704486871544167,3956337891494557,4265002771225814,4652150116936030]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4577 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab231 FermatRank62Midwindow.lab856) : False:=by
  exact c.finish FermatRank62Midwindow.lab231 FermatRank62Midwindow.lab856 h 1219767446077951 36 11562346707034856664793095854904846293767422895468206792051529588441843498691604929705557759416544602084875763187712 5781173353517509849794401543548039989944498893954836324508392319680142322065313412176309840211609285162866965252651 [2553102113249044,2635410161676681,2728548698815696,2834805965168102,2957163643010490,3099581069612655,3267431716740736]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4575 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab231 FermatRank62Midwindow.lab979) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4576 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4577 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4579 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab69 FermatRank62Midwindow.lab1710) : False:=by
  exact c.finish lab69 FermatRank62Midwindow.lab1710 h 721835618979967 36 12123999260675781862142085279152704107333469230038470405182224689729994488484048330770934933137962672675750688260318298112 6061999630337979595239895430926463699962456739767212771723987184718353723701712518763757566307710458150187375932832122229 [2461332345589306,2643331285836945,2867864622654919,3151816154503133,3522368242621276,4026266891220055,4751283794463634]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4580 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 lab774) : False:=by
  exact c.finish FermatRank60Midwindow.lab107 lab774 h 721835618979967 37 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088932476621085409033971817326552912767617807820327117951788736767713469518857984588064966070513599861 [2035321611971524,2143675284892842,2271513155922557,2424609911961603,2611272383683082,2843898323086268,3141848350015764,3537132516067285]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4578 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1710) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4579 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4580 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4574 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1714) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4575 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4578 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4570 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4571 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4574 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4556 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank60Midwindow.lab1138) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n4557 c card cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4570 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4536 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank60Midwindow.lab1141) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103582970397343∈X
  · exact n4537 c card cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4556 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4584 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab200 FermatRank62Midwindow.lab827) : False:=by
  exact c.finish FermatRank62Midwindow.lab200 FermatRank62Midwindow.lab827 h 1219767446077951 35 88213704735068181341500059928168077802791007198091177307522045810255763997586097180981123042423588577918058496 44106852367534435168037068213673936703953991290679203438952317549200245978918771075227545837910694397269125119 [4481137852015373,4863612961607256,5347715393070152,5980155938052509,6841450836315654,8083259248268529]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4586 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab388 FermatRank62Midwindow.lab944) : False:=by
  exact c.finish FermatRank62Midwindow.lab388 FermatRank62Midwindow.lab944 h 1219767446077951 35 369995094625115413273379067356955081400557532654982617345648946830138991958131357750577848301329427266716024422006784 184997547312559387322701963031594434188216211367049167741754647055602190884381180808737028408670179454491084050746879 [3852542419021142,4113692143957460,4432354478773126,4829879212299392,5339675644971914,6017127541560189]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4587 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1198) : False:=by
  exact c.finish FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1198 h 828652498124287 36 689169568242720166730469218188813107834304743735087322715015982892623156231141384226415023768934285764984832 344584784121364438100294097213886924348950439849479255191978765958789888518678098469644726674813945232051711 [2848635349546909,3061889085854027,3325484797245817,3659634181542009,4097040321842622,4694311173430788,5558685617919542]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4585 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1246) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4586 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4587 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4583 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1265) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4584 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4585 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4590 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab266 FermatRank62Midwindow.lab880) : False:=by
  exact c.finish FermatRank62Midwindow.lab266 FermatRank62Midwindow.lab880 h 1219767446077951 35 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880551995125045185432049237338553287542663796368913603622495522759985735831477272936582213709808755039 [3774198333915763,4021924642138263,4322859605103873,4696208646864124,5171684153273490,5797829130925974]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4591 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab164 FermatRank62Midwindow.lab1703) : False:=by
  exact c.finish FermatRank62Midwindow.lab164 FermatRank62Midwindow.lab1703 h 721835618979967 36 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485458736968031965451929274579175696519859818294693793736061689882860304261506227681131114269217729 [2696236573893226,2924810525502593,3213236972525824,3588566224155209,4097040321842620,4824783109935937,5952614422564632]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4589 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab164 FermatRank62Midwindow.lab1706) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4590 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4591 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4594 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab436 FermatRank62Midwindow.lab982) : False:=by
  exact c.finish FermatRank62Midwindow.lab436 FermatRank62Midwindow.lab982 h 1219767446077951 35 5919921514001846612374065077711281302408920522479721877530383149282223871330101724009245572821270836267456390752108544 2959960757000954527515572172239248205446509031723599043269825853857124931775676227733726546123145931936739216582133599 [3318200452729674,3495045107872214,3704439952058024,3956282703160798,4264936566838969,4652068722418200]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4595 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab236 FermatRank62Midwindow.lab1216) : False:=by
  exact c.finish FermatRank62Midwindow.lab236 FermatRank62Midwindow.lab1216 h 828652498124287 36 11026713091883522667687507491021009725348875899761397163440255726281970499698262147622640380302948572239757312 5513356545941839075514487539939768433599375313007481820144831628378550966741191152869423455545949415274596191 [2553081684255934,2714477046142438,2909203053130055,3148773540645974,3450695619580123,3842952639114855,4373218922624914]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4593 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab236 FermatRank62Midwindow.lab1281) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4594 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4595 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4597 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab75 lab900) : False:=by
  exact c.finish lab75 lab900 h 721835618979967 36 11562346707034856664793095854904846293767422895468206792051529588441843498691604929705557759416544602084875763187712 5781173353517512889789446084698371012182511948381407862253894144951273980937229803383374102143194325063695971773889 [2461313358812959,2643308761707477,2867837329684108,3151782190435108,3522324497390754,4026207891000295,4751198894110685]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4598 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 lab903) : False:=by
  exact c.finish FermatRank60Midwindow.lab141 lab903 h 721835618979967 37 21536549007585005210327163068400409619822023241721478834844249465394473632223168257075469492779196430155776 10768274503792698362250390411461217079013188221681726016470823303869556723700599435588346926418720777956801 [2035308979793531,2143660882682456,2271496522720777,2424590403729737,2611249070417997,2843869806970783,3141812423066126,3537085462538729]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4596 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1966) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n4597 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4598 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4592 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1969) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n4593 c card cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4596 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4588 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank62Midwindow.lab1973) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n4589 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4592 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4582 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank60Midwindow.lab1484) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n4583 c card cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4588 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n4582
