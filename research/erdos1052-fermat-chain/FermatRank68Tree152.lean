import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets10
import FermatRank60Sets18
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets10
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets02
import FermatRank66Sets05
import FermatRank68Extra0637
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Tree151

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4924 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab619 FermatRank62Midwindow.lab619) : False:=by
  exact _c.finish FermatRank62Midwindow.lab619 FermatRank62Midwindow.lab619 h 3000000000000001 39 18713545036540505782997884022725775969544847020975608700456838913300306415237034506118921129840429253013802992197139979049107456 9356772518270283207988616850379581563269089109107468840018939807536668603344052386824059788534934553782757538513471613397070079 [12036819965848462,13073131698756236,14377911878041091,16071009362460004,18356080833212287,21609366969925212,26611649260458681,35291843271800720,54064257608284316,124969575147509448]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4922 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab619 FermatRank62Midwindow.lab1211) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4923 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4924 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4926 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab844 FermatRank62Midwindow.lab844) : False:=by
  exact _c.finish FermatRank62Midwindow.lab844 FermatRank62Midwindow.lab844 h 3000000000000001 39 44582369211495600931960868602735696812655100628152512827794351726421370496290387792623252173128665854307920741543740882025341339514674610176 22291184605747881316296523225757428330254426735742792917233845300120854969013105253782439452904022722961012735254699875966941573553890076033 [10752662966314112,11537264014166918,12498556604516138,13703800337910892,15259353405937299,17343913894961616,20282622958386538,24735730243854129,32280172385826530,47846241151815102]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab376 FermatRank60Midwindow.lab376) : False:=by
  exact _c.finish FermatRank60Midwindow.lab376 FermatRank60Midwindow.lab376 h 3000000000000001 40 36549892649493175357417742231886281190517279337842985743079763502539660967259833019763517831719588384792583969135039021580288 18274946324746668944414668068515873918187472145363486997037479655129922521654240527498853867219013783351472877255874242861183 [8995157869130066,9480969032390889,10052457318166948,10734479464626570,11562536911885502,12589157127025313,13895490908157395,15613884171053740,17975808868421065,21426050055987654,26941988063356941]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4925 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab376 FermatRank62Midwindow.lab844) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4926 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4927 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab376 FermatRank62Midwindow.lab1211) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4922 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4925 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4917 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab376 FermatRank60Midwindow.lab869) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4918 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4921 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4932 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1613 FermatRank62Midwindow.lab1613) : False:=by
  exact _c.completeState row4932 (by simpa only [same4932] using h) (close4932)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4933 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab504 FermatRank64Midwindow.lab504) : False:=by
  exact _c.finish FermatRank64Midwindow.lab504 FermatRank64Midwindow.lab504 h 3000000000000001 38 5983744304424091039082470368765719810691409253922003109237413139953153918658328277764828066648392182636388134334076113806157353014136248837108400128 2991872152212053799196364242027830877391902287198295975276003290984138249933761672364524274719657846718925753711549097095825298739123853200382482049 [13731386152190844,15201006620143738,17137014253019557,19803294837544449,23709086749045754,29980485482801794,41700186193454057,71420453296724011,297867276133716690]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab504 FermatRank62Midwindow.lab1613) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4932 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4935 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab712 FermatRank64Midwindow.lab712) : False:=by
  exact _c.finish FermatRank64Midwindow.lab712 FermatRank64Midwindow.lab712 h 3000000000000001 38 9811287100117748695956394618506851631520728754933259934345115160176391049831794347144076921321778972204100743173054125335698449891328 4905643550058888547523322983505034786309726427436127446803445704327808748966739139485003675840492668888871721099828789381786223650301 [13128199055136004,14446357470276656,16158961649837082,18474213747060527,21778129778464240,26875898581197197,35772872216641568,55238847320009912,131656369203880740]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4936 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab546 FermatRank62Midwindow.lab546) : False:=by
  exact _c.finish FermatRank62Midwindow.lab546 FermatRank62Midwindow.lab546 h 3000000000000001 39 4905643550058874347978197309253425815760364377466629967172557580088195524915897173572038460660889486102050371586527062667849224945664 2452821775029445972778522488133178355802285365455762482083294711689873500577768611084072687833516173893376175937381534943284976559999 [10871955745074608,11678373644212182,12668870899296711,13914597235253941,15528792636992508,17703313676620006,20791185637617192,25520829557176760,33675724812097586,51088955128217624]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4934 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab546 FermatRank64Midwindow.lab712) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4935 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4936 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4930 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab546 FermatRank62Midwindow.lab1613) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4931 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4934 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4939 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab642 FermatRank64Midwindow.lab642) : False:=by
  exact _c.finish FermatRank64Midwindow.lab642 FermatRank64Midwindow.lab642 h 3000000000000001 38 382959635483141826501278103601006067884250192251008198991194440957001850794133009776948996265497099688728840597380871283594070592904719925574937608192 191479817741571513179681865058701013450823078092335012273615240635895760823118381506127174651782890284823690390200720531957431154032989917851092412857 [12128489462785707,13215297616279234,14595863235922331,16407898973926967,18891139006264234,22503289532040683,28240636517053288,38760387658407480,64315262197802187]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4940 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab293) : False:=by
  exact _c.finish FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab293 h 3000000000000001 39 313961187203767958270604627792219252208663320157864317899043685125644513594617419108610461482296927110531223781537732010742350396522496 156980593601884599671322396178887497007591575626536471249578746476498314381583242714093862855048321712145299100249378455533803329627207 [9866056042422312,10498356984612717,11258928760375010,12191209609120621,13360747001764913,14871314961572931,16897537022926453,19757794046372457,24100494251572898,31481277827469415]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4938 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab642) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4939 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4940 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4943 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab662 FermatRank64Midwindow.lab662) : False:=by
  exact _c.finish FermatRank64Midwindow.lab662 FermatRank64Midwindow.lab662 h 3000000000000001 38 5983744304424091039082470368765719810691409253922003109237413139953153918658328277764828066648392182636388134334076113806157353014136248837108400128 2991872152212054893548947541007944648366492039029923359313206081817778961607509066125198174421853318870825748374047392121306548927314878831256388937 [12128338835714072,13215113951987140,14595632970455500,16407599672647773,18890730586666006,22502692434688674,28239666760633915,38758501961043810,64309897451369642]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4944 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab308) : False:=by
  exact _c.finish FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab308 h 3000000000000001 39 4905643550058874347978197309253425815760364377466629967172557580088195524915897173572038460660889486102050371586527062667849224945664 2452821775029446869959855551061906228562903773878235185525375769760369875438468189751060252974293938560503738488293419500232824367287 [9865958925062607,10498244126443673,11258795449411030,12191048965321630,13360548545150532,14871061862224154,16897200354171245,19757319372760895,24099765204350728,31479992409670645]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4942 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab662) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4943 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4944 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4946 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab171 FermatRank64Midwindow.lab839) : False:=by
  exact _c.finish FermatRank66Midwindow.lab171 FermatRank64Midwindow.lab839 h 2887385612654527 39 46748002378313211242831799755982186021026634796265649290917290155884014989518189670037719270690563926846782299484969639110604320422939444039909376 23374001189156702687556867217909888069143243168865538571601534934211226009371980142070358222784440410226814844019752955426014385284058545157319007 [9391390625942726,9983171629667318,10693420660247048,11561668520529348,12647234763901765,14043381602346900,15905644024919587,18514220360082972,22430170051315085,28964993023375311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4947 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank66Midwindow.lab416) : False:=by
  exact _c.finish FermatRank60Midwindow.lab431 FermatRank66Midwindow.lab416 h 2887385612654527 40 38325340234834955843579666478542389185627846698958046618535606094439027538405446668531550473913199110172268528019742677092572069888 19162670117417573209470660006988283446071325538524687495675300240170404318488802295056362403594186349931693802439967308188036765857 [8044133281931863,8430183231451657,8878712328584186,9406223658443147,10035593555426823,10799476945724704,11746157381873530,12950167604146831,14532933090434078,16706533885365936,19877720619898544]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4945 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank64Midwindow.lab839) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4946 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4947 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4941 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank64Midwindow.lab866) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4942 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4945 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank62Midwindow.lab1883) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4938 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4941 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4929 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank60Midwindow.lab1499) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4930 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4937 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4952 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab756 FermatRank64Midwindow.lab756) : False:=by
  exact _c.finish FermatRank64Midwindow.lab756 FermatRank64Midwindow.lab756 h 3000000000000001 37 11413086518142873838581982362300338384039705760807043283915354041963870847050339274911552556320938458702827709835197665798487382915756700205056 5706543259071462145899544728260070130924407056228095244793841207871075730579856609502715282515852360970386793825373057473649916802970007784067 [8369817137228913,8807742767343592,9323439312424546,9939642510485840,10688907097174590,11619549114377795,12806497906747542,14372546172968017]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4953 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab277 lab277) : False:=by
  exact _c.finish lab277 lab277 h 3000000000000001 38 5706543259071436919290991181150169192019852880403521641957677020981935423525169637455776278160469229351413854917598832899243691457878350102528 2853271629535733049349630248477167882431506272242399173896430893176025785628757251513321980772056181147403656076077344760892961972922138476033 [7431564130542951,7740599847977013,8095967847486464,8508932078820914,8994729675379961,9574492227747349,10278401283497588,11151113997845388,12261623936820172]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4951 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab277 FermatRank64Midwindow.lab756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4952 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4953 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4955 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab374 lab374) : False:=by
  exact _c.finish lab374 lab374 h 3000000000000001 38 9356772518270252891498942011362887984772423510487804350228419456650153207618517253059460564920214626506901496098569989524553728 4678386259135150962713674993065503120125045559308382967289154433777140542995352842885827052200292330497498624316263759517953917 [7251251678958776,7540031607150679,7870903366993058,8253793166269696,8702014585506076,9233848299486073,9875096792698840,10663396619563767,11655881544280117]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4956 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab273 FermatRank64Midwindow.lab273) : False:=by
  exact _c.finish FermatRank64Midwindow.lab273 FermatRank64Midwindow.lab273 h 3000000000000001 39 4678386259135126445749471005681443992386211755243902175114209728325076603809258626529730282460107313253450748049284994762276864 2339193129567577101665580969952557809320920701508887526330253940562253832037413632575478285636395868613598793914507130711261183 [6573233437186009,6785932751304035,7025556950913166,7297563982529893,7608993868159342,7969086729647324,8390215077107331,8889334061301837,9490319684650839,10227901345008328]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4954 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab273 lab374) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4955 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4956 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4954
