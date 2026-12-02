import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank66Sets01
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Links0087
import FermatRank70Tree082

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2709 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab404 FermatRank64Midwindow.lab404) : False:=by
  exact _c.completeState row2709 (by simpa only [same2709] using h) (close2709)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab369 FermatRank62Midwindow.lab369) : False:=by
  exact _c.finish FermatRank62Midwindow.lab369 FermatRank62Midwindow.lab369 h 3000000000000001 41 90328077033530921579818822755555504119973512849067660775112550180421682358793386365086512378411793605564339060736 45164038516765640236534251562485444340351355004791740340116753578100258387157568071753841525083208894016461887839 [10319088368680878,10989355573313696,11794761959621471,12780759669787344,14015757465855445,15607708703601713,17737512414545612,20733150249835738,25257308251075503,32880568021014912,48446139803230106,97862509848401674]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2708 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab369 FermatRank64Midwindow.lab404) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2709 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2710 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2704 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab369 FermatRank62Midwindow.lab1033) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n2705 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2708 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1292 FermatRank62Midwindow.lab1292) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1292 FermatRank62Midwindow.lab1292 h 3000000000000001 39 840600950869159872729184669298253299279049926854824976642333511267558046001227535335277258505202963527376566924537208242176 420300475434581501141689778849342688996971342358016231594083483290406902909599447172293562805098087280481751023582561309993 [10475433573715891,11210554217369259,12106024199794450,13220730615778141,14646417129775822,16534314409898803,19152682334178448,23027166820760504,29346901045634365,41493990669655270]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab266 FermatRank64Midwindow.lab266) : False:=by
  exact _c.finish FermatRank64Midwindow.lab266 FermatRank64Midwindow.lab266 h 3000000000000001 40 689148536937949535978842336697048218688762762825528417778873826449750384207102862282459353472990368694796288 344574268468976333329906399789212898232244187739959215894310662273757298220842821229613832510355797298813143 [8805094398820967,9264777366303454,9803521948895556,10443644129638333,11216730720184985,12169011590364351,13370957300809322,14935564375583739,17056132827228442,20093015578534337,24803815662078859]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2713 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab266 FermatRank62Midwindow.lab1292) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2714 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2715 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2717 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab440 FermatRank64Midwindow.lab440) : False:=by
  exact _c.finish FermatRank64Midwindow.lab440 FermatRank64Midwindow.lab440 h 3000000000000001 40 1641798732166327876424188807223150975154394388388330032504557639194449308596147529951713395517974538139407357274486734848 820899366083167985061049969465289990454514334709928306376164832435115584559867002546768800079643138638134812615705461161 [8113961011113498,8484824799227855,8913684425448842,9415297946409585,10009894774075337,10725970227857688,11604987777501072,12709703353374302,14139846185957510,16064051116753076,18791795272477579]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab116 FermatRank64Midwindow.lab116) : False:=by
  exact _c.finish FermatRank64Midwindow.lab116 FermatRank64Midwindow.lab116 h 3000000000000001 41 1345993236206932687458676438861422302126489771143610190974362942284668719154497777895428424751934313857024 672996618103470213192807543477182985610623062815036488526412044544754344325696044729690603414348726938711 [7130926951757074,7385156467546496,7672730162378041,8000668449968880,8378111304667795,8817183472333406,9334321175853666,9952375518990832,10704080435920118,11638043149916644,12829693067286621,14402743612107003]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2716 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab116 FermatRank64Midwindow.lab440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2717 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2718 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2712 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab116 FermatRank62Midwindow.lab1292) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2713 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2716 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2721 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab577 FermatRank64Midwindow.lab577) : False:=by
  exact _c.finish FermatRank64Midwindow.lab577 FermatRank64Midwindow.lab577 h 3000000000000001 40 105075118858644984091148083662281662409881240856853122080291688908444755750153441916909657313150370440922070865567151030272 52537559429322780967096229919319360468173466952290486565146400791486195463490101121015003730273339281591778962573547617313 [7273609668319659,7549362032168553,7863154456168277,8223441540612123,8641383791198397,9132024304455389,9716137973045137,10423248856344037,11296777961365705,12403310347837972,13850419119235774]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2722 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab91 FermatRank66Midwindow.lab91) : False:=by
  exact _c.finish FermatRank66Midwindow.lab91 FermatRank66Midwindow.lab91 h 3000000000000001 41 86143567117243691997355292087131027336095345353191052222359228306218798025887857785307419184123796086849536 43071783558622118176220024472898445709532864685738374944323943472583215461432118670086977094010253926826463 [6488202922518054,6682450792381109,6899608649990306,7143983563132225,7421034415747503,7737784523912844,8103425314839808,8530222918604852,9034921183202151,9640990092985483,10382380247446794,11310108244087171]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2720 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab91 FermatRank64Midwindow.lab577) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2721 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2722 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab153 FermatRank66Midwindow.lab153) : False:=by
  exact _c.finish FermatRank66Midwindow.lab153 FermatRank66Midwindow.lab153 h 3000000000000001 41 205224841520790984553023600902893871894299298548541254063069704899306163574518441243964174439746817267425919659310841856 102612420760396180406820714080161534359154145385598007100293889279548695631144103040446789660980772011801506187445232801 [6113826402761024,6276697626011198,6457547458728023,6659526664836231,6886567916359874,7143644389413374,7437138258143344,7775377728646202,8169439967816110,8634387332110009,9191236658967095,9870224381440482]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2725 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank62Midwindow.lab87) : False:=by
  exact _c.finish FermatRank62Midwindow.lab87 FermatRank62Midwindow.lab87 h 3000000000000001 42 168249154525866585932334554857677787765811221392951273871795367785583589894312222236928553093991789232128 84124577262933926082658998597419677946944227653994757956868233965028166463573739642535724044979529472351 [5580698483209467,5700298081691274,5831521807952565,5976150881005398,6136350035066993,6314776610228527,6514729126243778,6740353081448875,6996931455266445,7291303582949132,7632483846242699,8032600989548011,8508370239394892]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2723 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank66Midwindow.lab153) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2724 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2725 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2719 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank64Midwindow.lab577) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2720 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2723 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2711 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank62Midwindow.lab1292) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n2712 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2719 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2703 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank62Midwindow.lab1303) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2704 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2711 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2695 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab87 FermatRank62Midwindow.lab1309) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n2696 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2703 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2730 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1027 FermatRank62Midwindow.lab1027) : False:=by
  exact _c.completeState row2730 (by simpa only [same2730] using h) (close2730)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2731 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab127 FermatRank64Midwindow.lab127) : False:=by
  exact _c.completeState row2731 (by simpa only [same2731] using h) (close2731)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2729 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab127 FermatRank62Midwindow.lab1027) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2730 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2731 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2733 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab376 FermatRank64Midwindow.lab376) : False:=by
  exact _c.finish FermatRank64Midwindow.lab376 FermatRank64Midwindow.lab376 h 3000000000000001 40 420300475434579936364592334649126649639524963427412488321166755633779023000613767667638629252601481763688283462268604121088 210150237717290670498843639619147956442609818812609190650699710130898608048067172744090372276434007764369750713152471856449 [11968975441267432,12962666348378084,14203977666934982,15798640909432319,17922572056933388,20891694056444860,25335818738133323,32717313532738627,47385859966527671,90650271173218191,3472113170081566286]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2734 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab261 FermatRank62Midwindow.lab261) : False:=by
  exact _c.finish FermatRank62Midwindow.lab261 FermatRank62Midwindow.lab261 h 3000000000000001 41 344574268468974767989421168348524109344381381412764208889436913224875192103551431141229676736495184347398144 172287134234488101019652116258040431690762887536418587780828793158983210634505876534042215039348478447454399 [9851501802044272,10448041600844427,11158366177671361,12018462851677736,13081283277736662,14428075053340050,16190196808116222,18594794888350495,22071580442520549,27543419384806040,37418433403587588,60589494189252493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2732 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab261 FermatRank64Midwindow.lab376) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2733 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2734 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2728 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab261 FermatRank62Midwindow.lab1027) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n2729 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2732 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2739 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1635 FermatRank62Midwindow.lab1635) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1635 FermatRank62Midwindow.lab1635 h 3000000000000001 38 1681201901738319745458369338596506598558099853709649953284667022535116092002455070670554517010405927054753133849074416484352 840600950869162870356921095588362789789891054769300483937147409154115011695011235231032233220496910958740451381425734477147 [10656038354885846,11445470432555740,12416419545015309,13639623521328528,15228063333345626,17374030451720507,20433532766537582,25147643086409804,33356068686886918]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2740 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab245 FermatRank68Midwindow.lab245) : False:=by
  exact _c.finish FermatRank68Midwindow.lab245 FermatRank68Midwindow.lab245 h 3000000000000001 39 840600950869159872729184669298253299279049926854824976642333511267558046001227535335277258505202963527376566924537208242176 420300475434581726311555384893280607743984362598057280805779495384210992266118326583151865072686048940493884445534109306953 [9157655997815488,9680546110253483,10300481628036513,11047242666233736,11964182472513920,13116954788255455,14609968874757929,16619937133276384,19471566254486381,23833514106516645]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2738 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab245 FermatRank62Midwindow.lab1635) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2739 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2740 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2742 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab367 FermatRank68Midwindow.lab367) : False:=by
  exact _c.finish FermatRank68Midwindow.lab367 FermatRank68Midwindow.lab367 h 3000000000000001 39 1378297073875899071957684673394096437377525525651056835557747652899500768414205724564918706945980737389592576 689148536937952558502754758467717422270485823398416753218889746319684397512315242392974757059324024352760997 [8892168836158307,9376816058641794,9948335954797810,10632385852028681,11465830032215815,12503608720629334,13831365104747362,15590376101352299,18031485624821423,21646870286270917]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n2742
