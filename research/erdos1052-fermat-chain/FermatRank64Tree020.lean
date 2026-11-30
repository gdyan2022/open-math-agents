import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets07
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets07
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank64Tree018
import FermatRank64Tree019

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n691 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab433 lab800) : False:=by
  exact c.finish FermatRank60Midwindow.lab433 lab800 h 2325376196328721 38 3835473945609910613027860110290807220861691000370649044402613852030778044568140914624437814258000075168763871232 1917736972804962551754968565171358412629530106217704294346149522964334942525490506938472735684352094631334861699 [10058189172623443,11051446268898443,12337470329900430,14068077094532110,16521983826998501,20272433069547763,26715904760796294,40377704786935179,88832962264703108]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n689 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab433 FermatRank62Midwindow.lab1785) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n690 c card cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n691 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n683 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab433 FermatRank60Midwindow.lab1257) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n684 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n689 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n679 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab433 FermatRank60Midwindow.lab1272) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n680 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n683 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n695 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab876 FermatRank60Midwindow.lab876) : False:=by
  exact c.finish FermatRank60Midwindow.lab876 FermatRank60Midwindow.lab876 h 3000000000000001 36 1169614411411051871776897740552310161319790496076277224923934795247041875396146326472774252020218097643628699016212427908841472 584807205705527228004058726029328606265918567502283121808064500097118682206596159240063653257751162020752764914695617268629037 [16293479658332788,18655329607437155,22037765750999811,27284615416761690,36523865767866529,57110630343833307,143216690072510573]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n696 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab535) : False:=by
  exact c.finish FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab535 h 3000000000000001 37 958883117574450347312953445618166476568651745190777688686424652177967455699395184027640461094003871636715995136 479441558787226626029364964134084275230528298722761789786547964505577960657774311209834901533052818997228562387 [12214038019263708,13353274894845014,14813971243072203,16754536014285827,19457915856875019,23483919768796419,30117520576605729,43105438537878224]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n694 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab535 FermatRank60Midwindow.lab876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n695 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n696 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n698 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab718 FermatRank60Midwindow.lab718) : False:=by
  exact c.finish FermatRank60Midwindow.lab718 FermatRank60Midwindow.lab718 h 3000000000000001 37 2284403147287210687064253399516230783827715812648978954929560146966878662883098293892137210976988471960212302766039898259456 1142201573643609245579703152176883630327112476527941089662201773295021855641594418159399057118543598509223663693081303551149 [10830585070219959,11677248872859356,12729195515105603,14071384223742491,15843158974494650,18290055788494797,21888771193818211,27702930191418438]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n699 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab469) : False:=by
  exact c.finish FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab469 h 3000000000000001 38 1872818589012598334595612198472981399548147939825737673215673148785092686912881218803985275574226311790460928 936409294506303134002186115547700246161557007678496085520760262143111066801890011574489034876489566316534099 [8970558373471026,9480503409662758,10085691937336036,10815555707573787,11713045508314773,12843400376628631,14310760191862145,16292239969046633,19115427130482098]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n697 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n698 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n699 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n693 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n694 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n697 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n702 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab573 FermatRank60Midwindow.lab1288) : False:=by
  exact c.finish lab573 FermatRank60Midwindow.lab1288 h 1899534375366751 37 4461656817565084882497282987290805809389316325420286345590791443181110957917460085420351297817332566503000972794804568064 2230828408782554273851658773963936028411628871554321467285007290876080847890748412848114145389068650056402142625089319933 [6975696810280227,7535030345464090,8232892043005402,9128018633818422,10317818842674258,11976471048212430,14449110474474514,18529773767781651]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n703 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab595 lab803) : False:=by
  exact c.finish FermatRank62Midwindow.lab595 lab803 h 1899534375366751 38 3657792993173513997104511366167838307248774528856896442797292568236139339988842882751882375963211131256832 1828896496586768198637614408109015353804681729233403989213804789895069515335825620204469043083897882350083 [6205137250686863,6610078189922187,7099095712545497,7701407868860732,8461544810987107,9450891734594369,10791527528646122,12710938047480402,15687098104602481]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n701 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab595 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n702 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n703 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n705 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab348 FermatRank62Midwindow.lab1786) : False:=by
  exact c.finish lab348 FermatRank62Midwindow.lab1786 h 1899534375366751 38 8714173471806806411127505834552355096463508448086496768732014537463107339682539229336623628549477668951173774989852672 4357086735903431574155018200630268635684213441036302619702222554703522002530425928635210520995162527680835936822012541 [5836359458812790,6182676414405427,6595800311779119,7097126046112574,7718275892255980,8508040197470980,9545857986143340,10970366164232913,13047167413821626]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n706 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 lab802) : False:=by
  exact c.finish FermatRank56Midwindow.set378 lab802 h 1899534375366751 39 7144126939792019525594748762046559193845262751673625864838462047336209648415708755374770265553146740736 3572063469896035948653406103770363270122237590662018764249367850411970684142165900888983511087215369091 [5320065731560515,5584710611309908,5893740428794121,6259343283260491,6698619361204276,7236332810303113,7909747054720564,8777649561763387,9938515634398640,11570800745029599]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n704 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank62Midwindow.lab1786) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n705 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n706 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n700 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n701 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n704 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n692 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1290) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n693 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n700 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n678 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab80) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n679 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n692 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab82) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n665 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n678 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n646 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab83) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n647 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n664 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n637 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n646 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n635 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n636 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n710 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab357 FermatRank58Midwindow.lab52) : False:=by
  exact c.finish lab357 FermatRank58Midwindow.lab52 h 1899534375366751 37 8509805181739103259413161624904263639984505556823409573200618435351616182304385471985960788976708894408885386870784 4254902590869573217391781964929129427998668718291661450491637504994291372228323737825137820866837004612572552820139 [7292648303662015,7917033221523353,8704923561814739,9730220273014485,11119259727258105,13107348080691479,16188548630409109,21606219895735941]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n711 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 lab789) : False:=by
  exact c.finish FermatRank58Midwindow.lab21 lab789 h 1899534375366751 38 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238963823923367353001548312730462086595160041990051753325055412246903286665579254004757589 [6447856847929599,6893999357098693,7437184482761397,8112938258467038,8976537736436674,10118952663297930,11701199898526981,14037836705310245,17837259999394300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n709 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n710 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n711 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n715 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730) : False:=by
  exact c.finish FermatRank60Midwindow.lab730 FermatRank60Midwindow.lab730 h 3000000000000001 36 584798282391890805718683875710180499048276469405487771889276216040634575476157328316216285307513414156681343506160624345284608 292399141195946695251641722441402636653285219760321175571992190200633437920363612352625830394497917118921543326080271910822957 [8144871402289071,8564522516272208,9058712824926595,9649237673870469,10367307369023664,11259246389391593,12396902772300004]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n716 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479) : False:=by
  exact c.finish FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab479 h 3000000000000001 37 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600620669381064741616722290340186780575887967942473804315277374930190935510048459500003847169763492307 [7061354804847162,7337273999402275,7653416518172417,8019269469270236,8447558057639929,8955755981154456,9568528231080276,10321854841328960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n714 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab730) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n715 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n716 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n717 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259) : False:=by
  exact c.finish FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259 h 1219767446077951 38 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365164804954897452423216838557666143475922156733333370024606369619726419093017405098017295363 [4559392045233901,4923737884174453,5377317641044554,5957488085631442,6725839695349832,7791651275012801,9369123952015684,11943078484833767,16893630066243741]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n713 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n714 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n717 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n713
