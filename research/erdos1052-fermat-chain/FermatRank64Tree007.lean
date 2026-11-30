import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets17
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank64Tree006

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n277 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab436 FermatRank62Midwindow.lab1847) : False:=by
  exact c.finish lab436 FermatRank62Midwindow.lab1847 h 2887385612654527 36 1180049474622980672446505026205875367007489566103097818276800802377771091130473932167214193911299690962877557493465088 590024737311492580081294556532830467185157204466370710291846134408684357574888095583018187856298492407943853611560489 [9466236341702856,10125393723035196,10931345347867514,11939272195718875,13235974422219875,14966305712042788,17391451786799096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n278 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 lab817) : False:=by
  exact c.finish FermatRank62Midwindow.lab467 lab817 h 2887385612654527 37 967438078805365116562939657794048960709128370620492722618695099741330996888596827085475680129220870144 483719039402684794426638497222592354451275385033139622545007540471512530256192148234310029052280340439 [8003775742590880,8418130186934605,8905512407768189,9487094256761485,10193107137018428,11068268275706376,12181637897865108,13645793407046197]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n276 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1847) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n277 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n278 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n272 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n273 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n276 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n264 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1877) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n265 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n272 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n246 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n247 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n264 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n283 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1415 FermatRank62Midwindow.lab1415) : False:=by
  exact c.finish FermatRank62Midwindow.lab1415 FermatRank62Midwindow.lab1415 h 3000000000000001 34 29841709195859555371151910443310782289461625862470112844746604440146141571938452751758807350410576669976181446050298842513932288 14920854597929803249516202967277780584290776391837280437693202014189065549098051518724987049882539831537444946012200036081727633 [19844712959472309,23913574570296318,30574143669919338,43459811163299926,78953736280459671]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n284 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab685 FermatRank62Midwindow.lab685) : False:=by
  exact c.finish FermatRank62Midwindow.lab685 FermatRank62Midwindow.lab685 h 3000000000000001 35 24465080857677237426562910936578110854200882620672470088777844011903340364703062885029212521217572726991952543744 12232540428838649699909929703534735631869404895232323208521624365241172708099259163993086022063024284902591292783 [13816892514309570,15455966300345091,17680487011322015,20872318226047779,25837687909271504,34623464253182636]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n282 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab685 FermatRank62Midwindow.lab1415) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n283 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n284 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n286 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab552 FermatRank62Midwindow.lab1853) : False:=by
  exact c.finish lab552 FermatRank62Midwindow.lab1853 h 2887385612654527 35 233138353092652776337124300338365486636418952050547756599582847188641731030769162123115682425082630234188917547267959707140096 116569176546326706738653734180132576424353158217656715015393307904618786819393299613423432451247263412077982011044531558290263 [12806981216708185,14246504087820770,16174755337030068,18891513685532124,23004742997104798,29963620179238260]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n287 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab580 lab826) : False:=by
  exact c.finish FermatRank62Midwindow.lab580 lab826 h 2887385612654527 36 191133444200603417395022741692016491048444395474003672568576906342994846599242678789290722822012286929624629248 95566722100302048218634857073765330412495757774693273951416959283919013056077681734333743714598375792184671913 [10133101470343212,10915740824525210,11887925934008753,13128002512486725,14764393015348729,17023215740310303,20343003766679593]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n285 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab580 FermatRank62Midwindow.lab1853) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n286 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n287 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n281 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab580 FermatRank62Midwindow.lab1878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n282 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n285 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n290 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1411 FermatRank62Midwindow.lab1411) : False:=by
  exact c.finish FermatRank62Midwindow.lab1411 FermatRank62Midwindow.lab1411 h 3000000000000001 35 2416741324027864417170442293669632751631338631379144331830888043269675194635210613078454669130341767091973237746616500224 1208370662013935737133522230891018978813101854212678735733163574811075681087721420645012704719899342958628275837165985353 [11985941401877456,13143884283920249,14644400485228793,16665905460559118,19536735332139591,23934495531095111]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab681 FermatRank62Midwindow.lab681) : False:=by
  exact c.finish FermatRank62Midwindow.lab681 FermatRank62Midwindow.lab681 h 3000000000000001 36 1981313185393387758720900419162212271532294903030769095923087564270245881627846301871054192904644342054912 990656592696697584332990927759747740474868976044899483390121247080185102559766061927985230412970839576503 [9625884387841646,10274225637851170,11063208742472675,12044164417491848,13296862439808509,14952373554173627,17242210700791765]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n289 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab681 FermatRank62Midwindow.lab1411) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n290 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n291 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab460 FermatRank62Midwindow.lab1849) : False:=by
  exact c.finish lab460 FermatRank62Midwindow.lab1849 h 2887385612654527 36 18880791593967690759144080419294005872119833057649565092428812838044337458087582914675427102580795055406040919895441408 9440395796983882571611183486985702014006069856014770398397954059391460961789480689373902367632023096346907718816217183 [9137822408235722,9740254117358172,10471199862357226,11376692625704484,12527731263460286,14039860523103742,16114606422814998]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 lab821) : False:=by
  exact c.finish FermatRank62Midwindow.lab498 lab821 h 2887385612654527 37 15479009260885841865007034524704783371346053929927883561899121595861295950217549233367610882067533922304 7739504630442957768659391231171563672100997599677558155216981191375509181231721750006196202007255484833 [7773929296698247,8157413032098451,8606212253854014,9138567255667851,9780207285015275,10568633613713071,11560721743715788,12847088640160050]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n292 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1849) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n293 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n294 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n288 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n289 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n292 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n280 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n281 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n288 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n298 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab669 lab669) : False:=by
  exact c.finish lab669 lab669 h 3000000000000001 35 233138353092652776337124300338365486636418952050547756599582847188641731030769162123115682425082630234188917547267959707140096 116569176546326779020289536326030254978120937860614683353291632604718636826536102397478835183454155663344631233374922210761199 [10438539459467512,11259671950702404,12284587758090723,13599894116708669,15349375335091327,17790504405079322]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n299 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab314 lab314) : False:=by
  exact c.finish lab314 lab314 h 3000000000000001 36 191133444200603417395022741692016491048444395474003672568576906342994846599242678789290722822012286929624629248 95566722100302107477173060040886791935971843884095380383419835594178234219028595768796519524985501350929221649 [8627325628989306,9115878150383560,9697325828331005,10400947379046125,11269770035354557,12369712837145598,13807146104968581]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n297 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab314 lab669) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n298 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n299 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n301 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab539 lab847) : False:=by
  exact c.finish lab539 lab847 h 2887385612654527 36 1821393383536349815133783596393480364347023062894904348434240993661263523677884079086841268945958048704600918338030935212032 910696691768178889625765115816406615349726377945865327864327963731713296377789545179305943842615097282954435253215271362089 [8233198439966764,8693044890484732,9239448939539722,9899388982508899,10712354825725513,11738551661462146,13074533819380361]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n302 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab567 lab823) : False:=by
  exact c.finish FermatRank62Midwindow.lab567 lab823 h 2887385612654527 37 1493230032817214198398615169468878836315971839640653691942007080804647239056583428041333772046970991637692416 746615016408610975900481182077709103515119451398900714315614104485697892054601454575758292418783049429422039 [7125840855431348,7428752669509203,7778293656289782,8186128522347362,8668166628630468,9246685937475341,9953874125184027,10838028063289245]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n300 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab567 lab847) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n301 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n302 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab567 FermatRank62Midwindow.lab1876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n297 c card cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n300 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n305 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab657 lab657) : False:=by
  exact c.finish lab657 lab657 h 3000000000000001 36 18880791593967690759144080419294005872119833057649565092428812838044337458087582914675427102580795055406040919895441408 9440395796983888425364903317997204764295811776058602059852025951258261213803294664521320774619874873019550843383906359 [7895179205368666,8281257685525659,8733449833096165,9270328235892361,9918140712531301,10715231918784617,11719919678679502]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab303 lab303) : False:=by
  exact c.finish lab303 lab303 h 3000000000000001 37 15479009260885841865007034524704783371346053929927883561899121595861295950217549233367610882067533922304 7739504630442962567732967635602772271504727528793662398049464892562731483131528977270094285917427044809 [6877869417477713,7134025138862066,7426415504452954,7763314070815659,8155720730547578,8618585522708243,9172756682946160,9848207680440379]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n304 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab303 lab657) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n305 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n306 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab331 lab830) : False:=by
  exact c.finish lab331 lab830 h 2887385612654527 37 147506184327872584055813128275734420875936195762887227284600100297221386391309241520901774238912461370359694686683136 73753092163936703520472221688770336891591740768225104541615842672906158866956361482159374891601485199965669338434849 [6631625059142993,6879429301610727,7162359001295225,7488452224772788,7868402129613381,8316751910695008,8853798936868509,9508753030138119]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n308
