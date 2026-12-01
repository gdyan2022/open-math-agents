import BinaryChildSieveClash01
import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank66Extra558
import FermatRank66Tree117

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3828 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab138 FermatRank60Midwindow.lab814) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3831 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab322 FermatRank60Midwindow.lab633) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3833 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab449 FermatRank60Midwindow.lab690) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3836 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab788 FermatRank60Midwindow.lab788) : False:=by
  exact _c.completeState row3836 (by simpa only [same3836] using h) (close3836)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3837 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab601 FermatRank62Midwindow.lab601) : False:=by
  exact _c.completeState row3837 (by simpa only [same3837] using h) (close3837)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3835 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab601 FermatRank60Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3836 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3837 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3839 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab743 FermatRank62Midwindow.lab743) : False:=by
  exact _c.completeState row3839 (by simpa only [same3839] using h) (close3839)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3840 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab159 FermatRank60Midwindow.lab159) : False:=by
  exact _c.completeState row3840 (by simpa only [same3840] using h) (close3840)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3838 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab159 FermatRank62Midwindow.lab743) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3839 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3840 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3834 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab159 FermatRank60Midwindow.lab788) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3835 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3838 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3832 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab159 FermatRank60Midwindow.lab800) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3833 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3834 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3830 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab159 FermatRank60Midwindow.lab820) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3831 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3832 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3843 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab626 FermatRank60Midwindow.lab626) : False:=by
  exact _c.finish FermatRank60Midwindow.lab626 FermatRank60Midwindow.lab626 h 3000000000000001 38 6413472016678372436898613976202078604207052977244046688832934252032436869926178529184638004012144255235486375437402112 3206736008339198308039252273947502564472873241888206445786965361216542659354356084550769084408123449714694972912925163 [10079412855884780,10766055675298077,11600202114820344,12635101408686586,13953139811136397,15688927899750601,18078474330083051,21576812032914537,27188832341916957]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3844 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab287 FermatRank60Midwindow.lab287) : False:=by
  exact _c.finish FermatRank60Midwindow.lab287 FermatRank60Midwindow.lab287 h 3000000000000001 39 5257946535054932912677530045996193754839361142998407918663146842137322664116984437762565794135546003456 2628973267527478523034970221363329941457857459184580499934139188910749611397297646516087080065053601813 [8496936998331115,8927405282511222,9431022323405213,10028164447720674,10747550671833597,11630999261463468,12741857467434139,14180902590290111,16118778899417047,18869238549809320]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3842 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab287 FermatRank60Midwindow.lab626) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3843 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3844 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3847 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab669 FermatRank60Midwindow.lab669) : False:=by
  exact _c.finish FermatRank60Midwindow.lab669 FermatRank60Midwindow.lab669 h 3000000000000001 38 26900051333442164225573604194840283097940059130666614003158731465036658093278850309673243918780152698311221446442597427970048 13450025666721149960826942095176392906038774599336539296521891694637473730996750648822602678307401323485582444603463722440683 [7533024893287958,7853757114042852,8223331694732109,8653825013530580,9161652255567814,9769708265360734,10510914794090489,11434384559104435,12616770004820300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3848 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab410 FermatRank60Midwindow.lab410) : False:=by
  exact _c.finish FermatRank60Midwindow.lab410 FermatRank60Midwindow.lab410 h 3000000000000001 39 22053426183767045335375014982042019450697751799522794326880511452563940999396524295245280760605897144479514624 11026713091883587331450657996247657411717211426903231969500650093085800025188259902993961875753420460861133333 [6650429694024077,6870429880393357,7118648155427346,7400885598181790,7724650385143377,8099835594569664,8539747815564237,9062718381800187,9694722377090922,10473826374935901]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3846 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab410 FermatRank60Midwindow.lab669) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3847 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3848 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3850 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab241 FermatRank60Midwindow.lab778) : False:=by
  exact _c.finish FermatRank64Midwindow.lab241 FermatRank60Midwindow.lab778 h 1219767446077951 39 21031786140219731650710120183984775019357444571993631674652587368549290656467937751050263176542184013824 10515893070109952163200164587293581544711798655747095127199962840243176948703795743405274094186739847061 [4750174494602190,5141808158325269,5631172309571824,6260064475339762,7098079722916293,8270327462103190,10026572616129863,12947991025408622,18769706685823916,36067703660342143]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3851 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank64Midwindow.lab319) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s376 FermatRank64Midwindow.lab319 h 1219767446077951 40 41077707305116663380293203484345263709682508929675061864555834704197833313413940920020045266683953152 20538853652558525104596860327943363550140471866048215175171415758678196190902338793982257849275224597 [4247635815234915,4536373983270982,4885985292457265,5317988421055445,5865399288102515,6581593417702525,7558860030854910,8971769067840338,11195168386979408,15206905612067117,24616008057624313]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3849 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n3850 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3851 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3845 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab794) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3846 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3849 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3841 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab807) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n3842 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3845 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3829 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab820) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n3830 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3841 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3827 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab829) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n3828 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3829 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3825 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatRank60Midwindow.lab833) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n3826 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3827 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3823 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s809) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n3824 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3825 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3821 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s812) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n3822 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3823 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3819 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s814) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n3820 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3821 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3817 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s815) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791682765247∈X
  · exact n3818 _c _card _cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3819 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3815 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s376 FermatWindowSuccessorSieve.s816) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791489393023∈X
  · exact n3816 _c _card _cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3817 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3855 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s414 FermatWindowSuccessorSieve.s1011) : False:=by
  exact upper_fail h _c.high (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n3855
