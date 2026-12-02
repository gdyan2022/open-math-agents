import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets03
import FermatRank62Sets23
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets05
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Tree183

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5948 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab307 FermatRank64Midwindow.lab307) : False:=by
  exact _c.finish FermatRank64Midwindow.lab307 FermatRank64Midwindow.lab307 h 3000000000000001 41 193986948131569510717579551498982121357986712140876766343854360227254552927680438343196963552993813398230144740360468824064 96993474065785138748080597839489338378706735516757049616838380976253283561968308025883355187989394280629153434384953216037 [10372570470526196,11051556993382430,11868294144847985,12869433835467117,14125374848715479,15747575603816858,17923598747928203,20995436719948019,25659643742400275,33587589765971018,50048473316805252,104870838043455359]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5946 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab307 FermatRank64Midwindow.lab661) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5947 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5948 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5950 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab170 FermatRank64Midwindow.lab837) : False:=by
  exact _c.finish FermatRank66Midwindow.lab170 FermatRank64Midwindow.lab837 h 2887385612654527 41 1848585658553911598751591744790591054429235608547751763037403253596862505507058889780159197169681555667521393063895768903841780361854976 924292829276959637489032850452961987131531647741813193371975858001843773153948742876392627757459109454224971164321895087611285950217757 [9873602903439296,10509301357943924,11272268949184563,12204976719884038,13371158266889059,14871019379502257,16871683142877826,19674243634920705,23881656572471954,30903553536601362,44983239963003450,87511652117019910]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5951 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab290 FermatRank66Midwindow.lab415) : False:=by
  exact _c.finish FermatRank62Midwindow.lab290 FermatRank66Midwindow.lab415 h 2887385612654527 42 1515523032277886802481090246085797823109271188600599737061362189275426194747503424556226277757764167173673005784066162688 757761516138947169069214345696554734639261318359490087870844231534134248785019176556505343827402786250072701623275227107 [8446770400630198,8862985798585696,9346566373286647,9915306939678057,10593874894581276,11417482648794886,12438196725431616,13736392249442352,15443018676464153,17786803850897912,21206462658273387,26663457949794430,36750931912032280]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5949 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab290 FermatRank64Midwindow.lab837) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5950 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5951 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5945 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab290 FermatRank62Midwindow.lab1869) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5946 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5949 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab290 FermatRank62Midwindow.lab1954) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5938 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5945 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5956 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab754 FermatRank64Midwindow.lab754) : False:=by
  exact _c.finish FermatRank64Midwindow.lab754 FermatRank64Midwindow.lab754 h 3000000000000001 39 451314858045388573913962828318015394147762599743103457772803528710171510133559299262734178996504286051640965103490177955039497158656 225657429022695284451445820286410136036787872883455574111873964713901310920879623185880084305869069483855835950241948234618303207817 [8822745434607201,9297638247393512,9856872645329680,10525107078829607,11337650241594529,12346907029618482,13634150874594500,15332577340597666,17676648709804547,21120918767318435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5957 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab276 FermatRank68Midwindow.lab276) : False:=by
  exact _c.finish FermatRank68Midwindow.lab276 FermatRank68Midwindow.lab276 h 3000000000000001 40 225657429022694286956981414159007697073881299871551728886401764355085755066779649631367089498252143025820482551745088977519748579328 112828714511347720379745477488305454321668256008854406334080767044863405134595858672025696679307607681094101493690396086327070177283 [7823086781549852,8159443215012529,8546230871907194,8995710960595560,9524469930563545,10155511140727134,10921690325002915,11871622848882464,13080420303433808,14670589174123848,16856414618083232]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5955 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab276 FermatRank64Midwindow.lab754) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5956 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5957 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5959 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab373 FermatRank68Midwindow.lab373) : False:=by
  exact _c.finish FermatRank68Midwindow.lab373 FermatRank68Midwindow.lab373 h 3000000000000001 40 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151110198261346802021259953737467296064947007051305811425340311643685988774079086051408549107206201122690167 [7633265615310312,7948011320982135,8308636106205150,8725959944234547,9214495422919444,9794169939695972,10493110907348972,11352347239951968,12434164529414048,13837919464618232,15732440878167656]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5960 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab271 FermatRank64Midwindow.lab271) : False:=by
  exact _c.finish FermatRank64Midwindow.lab271 FermatRank64Midwindow.lab271 h 3000000000000001 41 185000370151109228818492461680395242078768455639721647590498314120535424163513601630398715546602071188192505588875264 92500185075555163203561080249902541303851212152843354777935657988177315775616665154056424960437708958993665127399933 [6910617485420623,7143410364391662,7405673123141410,7703379911140159,8044236678661539,8438357730240676,8899286326300296,9445582353995061,10103382170498420,10910704052072102,11925066079565029,13237826973921684]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5958 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab271 FermatRank68Midwindow.lab373) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5959 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5960 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5954 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab271 FermatRank64Midwindow.lab754) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5955 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5958 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5963 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab727 FermatRank64Midwindow.lab727) : False:=by
  exact _c.finish FermatRank64Midwindow.lab727 FermatRank64Midwindow.lab727 h 3000000000000001 40 881474332119899558425708649058623816694848827623248940962506892012053730729608006372527693352547433694611259967754253818436517888 440737166059952259316356319732876736222784094443835141146956304104497218298522128039566129685583203883099510646397566481914099209 [7108367303306273,7367055951093452,7660511041735813,7996246116683942,8384107841158451,8837257833498226,9373695869197259,10018707965936477,10808968298209357,11799763797347470,13078517888924326]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5964 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab229 FermatRank68Midwindow.lab229) : False:=by
  exact _c.finish FermatRank68Midwindow.lab229 FermatRank68Midwindow.lab229 h 3000000000000001 41 440737166059949779212854324529311908347424413811624470481253446006026865364804003186263846676273716847305629983877126909218258944 220368583029976282302753486712521768298174662914405260388489986613289197431389924648444565072716249171224101465539331537341743491 [6487496041634688,6681682210472037,6898768300436879,7143058929584387,7420009718052682,7736639551407223,8102133713284688,8528749604348508,9033218313187164,9638990545252307,10379986597750256,11307173108883621]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5962 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab229 FermatRank64Midwindow.lab727) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5963 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5964 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5966 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab351 FermatRank68Midwindow.lab351) : False:=by
  exact _c.finish FermatRank68Midwindow.lab351 FermatRank68Midwindow.lab351 h 3000000000000001 41 722657695902770425072236178439043914370189279842662685900384039533341500638725006368744982603914340578876974956544 361328847951387542023069952831514090374908021266392025010003242341772134452208235426937312709539235743858520455159 [6359547433461758,6542718887172267,6747016165828127,6976317702759646,7235513190955567,7530856159499539,7870475118239172,8265133212971625,8729389779187534,9283435846418947,9956108641342063,10790074538424981]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5967 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab176 FermatRank64Midwindow.lab176) : False:=by
  exact _c.finish FermatRank64Midwindow.lab176 FermatRank64Midwindow.lab176 h 3000000000000001 42 361328847951385212536118089219521957185094639921331342950192019766670750319362503184372491301957170289438487478272 180664423975693896153893724930112291704944779829542286256422468793543133767536573383949223416857792790000906172541 [5882618137953035,6023791226145966,6179503975333869,6352124532627060,6544564851884702,6760446296251801,7004329681516476,7282041044334075,7601143069914764,7971634280263545,8407015602822971,8925971143046631,9555119622505829]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5965 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab176 FermatRank68Midwindow.lab351) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5966 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5967 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5961 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab176 FermatRank64Midwindow.lab727) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5962 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5965 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5953 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab176 FermatRank64Midwindow.lab754) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n5954 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5961 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5971 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab308 FermatRank66Midwindow.lab308) : False:=by
  exact _c.finish FermatRank66Midwindow.lab308 FermatRank66Midwindow.lab308 h 3000000000000001 40 225657429022694286956981414159007697073881299871551728886401764355085755066779649631367089498252143025820482551745088977519748579328 112828714511347761649689149548345458895859175240249747422622696176411247443650421342963469721025852921624232511133924340402224498779 [7300806947695306,7579419068989352,7896629377334134,8261055758551411,8684087893942061,9181099075948551,9773354700541013,10491134229288027,11379073466162536,12505817127043040,13982669321710787]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5972 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab139 FermatRank66Midwindow.lab139) : False:=by
  exact _c.finish FermatRank66Midwindow.lab139 FermatRank66Midwindow.lab139 h 3000000000000001 41 185000370151109228818492461680395242078768455639721647590498314120535424163513601630398715546602071188192505588875264 92500185075555197037833182493418769668751012662950620535361485909879975806051613012884048091785627543974846381048229 [6509305710419023,6705399860597674,6924705879402967,7171604460007745,7451652634461322,7772007038227788,8142044102640764,8574293053937971,9085882677130106,9700865258704287,10454107932414628,11398140965597277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5970 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab139 FermatRank66Midwindow.lab308) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5971 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5972 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5974 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab241 FermatRank66Midwindow.lab241) : False:=by
  exact _c.finish FermatRank66Midwindow.lab241 FermatRank66Midwindow.lab241 h 3000000000000001 41 1762948664239799116851417298117247633389697655246497881925013784024107461459216012745055386705094867389222519935508507636873035776 881474332119905286623364157644579897876694493305528475706002628286632066272718381485914107281669949683019285397103437690335213469 [6309217975773103,6488140228039474,6687516249012534,6911065968819727,7163469591691243,7450698832679293,7780495422136127,8163079379017773,8612226969669501,9146964919810999,9794335186525429,10594112417265815]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5975 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab86 FermatRank66Midwindow.lab86) : False:=by
  exact _c.finish FermatRank66Midwindow.lab86 FermatRank66Midwindow.lab86 h 3000000000000001 42 1445315391805540850144472356878087828740378559685325371800768079066683001277450012737489965207828681157753949913088 722657695902775713666690927565997423235049534324867635019540332337434653774718802250704600233629513826365580152419 [5739071786958631,5869785310033565,6013599813408055,6172588808989378,6349287749869095,6546830257824070,6769135580952166,7021171261145915,7309328738208173,7641972914966490,8030267544568808,8489452687869247,9040892127775382]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5973 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab86 FermatRank66Midwindow.lab241) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5974 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5975 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5969 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab86 FermatRank66Midwindow.lab308) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5970 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5973 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5978 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab295 FermatRank66Midwindow.lab295) : False:=by
  exact _c.finish FermatRank66Midwindow.lab295 FermatRank66Midwindow.lab295 h 3000000000000001 41 440737166059949779212854324529311908347424413811624470481253446006026865364804003186263846676273716847305629983877126909218258944 220368583029976362908112221204884675044227125883334112892317870494856324064719054379803731997026366363389560399026731628088901083 [6132560626147370,6296940183514730,6479526607817870,6683522162179662,6912926839837945,7172803269755571,7469654693855227,7811976635391140,8211083100341631,8682381116012218,9247405668058218,9937202742958224]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5979 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab129 FermatRank66Midwindow.lab129) : False:=by
  exact _c.finish FermatRank66Midwindow.lab129 FermatRank66Midwindow.lab129 h 3000000000000001 42 361328847951385212536118089219521957185094639921331342950192019766670750319362503184372491301957170289438487478272 180664423975693962236456424624559672244538714203559811663834304048026525402016130456879870371439740479895920413733 [5595931160077479,5716580339196223,5848990783927533,5994970402970096,6156717658826485,6336933050384593,6538971094464480,6767051076901813,7026554912693698,7324457228198941,7669961612961215,8075468357433213,8558094323415712]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5977 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab129 FermatRank66Midwindow.lab295) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5978 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5979 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n5977
