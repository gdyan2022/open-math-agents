import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets07
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets07
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank68Sets02
import FermatRank68Sets05
import FermatRank68Tree022
import FermatRank68Tree023

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n820 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab573 lab435) : False:=by
  exact _c.finish FermatRank64Midwindow.lab573 lab435 h 2325376196328721 41 4461656817565084882497282987290805809389316325420286345590791443181110957917460085420351297817332566503000972794804568064 2230828408782554273851658773963936028411628871554321467285007290876080847890748412848114145389068650056402142625089319933 [7729826195175386,8206657311441405,8775771503512355,9466828762624999,10323724571719001,11414294912211379,12849214379601910,14822151636398929,17705514929639772,22318500079060098,30884179285080493,52291025057407594]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n818 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab573 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n819 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n820 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n822 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab421 lab421) : False:=by
  exact _c.finish lab421 lab421 h 3000000000000001 41 117049375781552447907344363717370825831960784923420686169513362183556458879642972248060236030822756200218624 58524687890776551546385874739118946424678453750659173556096797143008293970362567695400615757993308107732703 [7324681237481342,7598524541801942,7909392361325852,8265337857294067,8676932271475852,9158332584453564,9728942727410661,10416092637206400,11259545489782852,12319475355501873,13691491693306473,15537226442747041]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n823 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab595 lab432) : False:=by
  exact _c.finish FermatRank62Midwindow.lab595 lab432 h 2325376196328721 42 3657792993173513997104511366167838307248774528856896442797292568236139339988842882751882375963211131256832 1828896496586768198637614408109015353804681729233403989213804789895069515335825620204469043083897882350083 [6858309592864427,7200663074650337,7598954354485819,8068112777298449,8628899175109502,9311061260781067,10158786497432038,11240673604481684,12669291272549365,14643130190188460,17547914059575028,22245494297434225,31136394998246577]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n821 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab595 FermatRank64Midwindow.lab803) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n822 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n823 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n817 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab595 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n818 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n821 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n825 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab348 FermatRank62Midwindow.lab1786) : False:=by
  exact _c.finish FermatRank64Midwindow.lab348 FermatRank62Midwindow.lab1786 h 1899534375366751 42 8714173471806806411127505834552355096463508448086496768732014537463107339682539229336623628549477668951173774989852672 4357086735903431574155018200630268635684213441036302619702222554703522002530425928635210520995162527680835936822012541 [6450713086056241,6851073864611419,7328667013087910,7908226165668297,8626308350168448,9539317797164433,10739090234411258,12385897282198450,14786789735664510,18613519957348710,25672703919962995,43054643374117766,154982332210621366]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank64Midwindow.lab802) : False:=by
  exact _c.finish FermatRank56Midwindow.set378 FermatRank64Midwindow.lab802 h 1899534375366751 43 7144126939792019525594748762046559193845262751673625864838462047336209648415708755374770265553146740736 3572063469896035948653406103770363270122237590662018764249367850411970684142165900888983511087215369091 [5865713498900055,6172574886184635,6530901556231323,6954825870289434,7464175859627622,8087666082103480,8868504273474572,9874855756983811,11220904748514593,13113574177700212,15970664599249322,20781330495523050,30590127273112274,61607455119948327]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n824 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank62Midwindow.lab1786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n825 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n826 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n816 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n817 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n824 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n808 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1290) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n809 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n816 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n792 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab80) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n793 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n808 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab82) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n779 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n792 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab83) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n761 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n778 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n750 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set717) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n751 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n760 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n748 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set725) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n749 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n750 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n831 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab52 FermatRank58Midwindow.lab52) : False:=by
  exact _c.finish FermatRank58Midwindow.lab52 FermatRank58Midwindow.lab52 h 3000000000000001 40 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907826271277453625643662206828559560512600182101169933834441136874609120336047437702811844090369515561682599 [8796703579470392,9255250086345721,9792574679406270,10430886149139746,11201607143299452,12150705350941430,13348210672794721,14906330336201639,17016830374943120,20036739882462899,24715268842383126]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n832 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab357 FermatRank64Midwindow.lab357) : False:=by
  exact _c.finish FermatRank64Midwindow.lab357 FermatRank64Midwindow.lab357 h 3000000000000001 41 8509805181739103259413161624904263639984505556823409573200618435351616182304385471985960788976708894408885386870784 4254902590869573217391781964929129427998668718291661450491637504994291372228323737825137820866837004612572552820139 [8081042714868719,8438339058178291,8849686007469173,9328352064897013,9892335695770751,10566679217596678,11387288341793121,12407539428018168,13710376917116815,15432078797723773,17813334473221621,21322931285188483]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n830 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab357 FermatRank58Midwindow.lab52) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n831 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n832 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n834 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab789 FermatRank64Midwindow.lab789) : False:=by
  exact _c.finish FermatRank64Midwindow.lab789 FermatRank64Midwindow.lab789 h 3000000000000001 41 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167646783600999129480932813554028369079174553329634604978499147272643422643858303350965513049 [7639296584893146,7946515260820873,8297308090686809,8701653158023179,9172826825003167,9728889315210753,10395052737052714,11207610276789920,12220775560427356,13519300977597020,15243505520910079,17643741607343660]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n835 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab21) : False:=by
  exact _c.finish FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab21 h 3000000000000001 42 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238963823923367353001548312730462086595160041990051753325055412246903286665579254004757589 [7126578621395873,7373971071631531,7652918091167636,7969868032649100,8333154691531209,8753740760024661,9246343182724843,9831190717144895,10536870858270078,11405144616824634,12499522699428582,13921544506415686,15844252366297960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n833 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank64Midwindow.lab789) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n834 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n835 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n829 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n830 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n833 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n839 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730) : False:=by
  exact _c.finish FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730 h 3000000000000001 40 584798282391890805718683875710180499048276469405487771889276216040634575476157328316216285307513414156681343506160624345284608 292399141195946695251641722441402636653285219760321175571992190200633437920363612352625830394497917118921543326080271910822957 [9049857113654523,9543325089560460,10124443745506194,10818842240400223,11663220790151622,12712052375119540,14049823141940005,15815005048788495,18251374368347944,21831611844793081,27608396325435419]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n840 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479) : False:=by
  exact _c.finish FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479 h 3000000000000001 41 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600620669381064741616722290340186780575887967942473804315277374930190935510048459500003847169763492307 [7824744513479287,8152526666002528,8528092691677836,8962712936243205,9471504488869011,10075225478798763,10803177035090635,11698102153506155,12824892287045935,14287068414900672,16260551871180877,19070369986889271]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab730) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n839 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n840 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n842 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab200 FermatRank60Midwindow.lab1259) : False:=by
  exact _c.finish lab200 FermatRank60Midwindow.lab1259 h 1899534375366751 41 2230794369561815484835603840998903287640098224687915879157102919116814072494000825168287705065510376415922850855854800896 1115397184780916124199449871372445212925585520931330703765163521355861007138153173776554042770744675735773549699088841213 [5456033871652772,5723958139072836,6035538645488127,6402391992088654,6840657378505455,7373434852751864,8034991632161183,8878437902367481,9990742877715497,11524833099587808,13776748655144125,17404185746298291]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n843 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 lab436) : False:=by
  exact _c.finish FermatRank60Midwindow.lab441 lab436 h 1899534375366751 42 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365164804954897452423216838557666143475922156733333370024606369619726419093017405098017295363 [5039328049995364,5251024787250411,5493332197254994,5773407008475683,6100825487002169,6488700328649594,6955479167202393,7527964955663979,8246650353732275,9175737180887406,10423464719748695,12187682396619808,14872786556238608]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n841 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n842 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n843 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n837 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n838 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n841 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n846 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab720 FermatRank60Midwindow.lab720) : False:=by
  exact _c.finish FermatRank60Midwindow.lab720 FermatRank60Midwindow.lab720 h 3000000000000001 41 1089271683975850801390938229319044387057938556010812096091501817182888417460317403667077953568684708618896721873731584 544635841987929742902613610464878493177963088562145603205807381148613624553927706045564674106054487401207701748180013 [5142562014760346,5236050030618578,5338068738012394,5449841582137979,5572837704102081,5708836877860675,5860016191815438,6029067472127519,6219358966500354,6435162056796504,6681975706376955,6967001602449258]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n847 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab471) : False:=by
  exact _c.finish FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab471 h 3000000000000001 42 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005146274317213010494782549379506696261609591544298698510400257132392624225640277174174163 [4776793981222739,4846808453485275,4922567108051930,5004807086571480,5094397295339078,5192369223796015,5299956837291619,5418648822123280,5550257887837982,5697013997787277,5861691755230728,6047787492928589,6259770265412250]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n847
