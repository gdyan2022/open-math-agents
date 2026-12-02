import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets18
import FermatRank62Sets23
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
import FermatRank70Links0359
import FermatRank70Tree172

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5597 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab642 FermatRank64Midwindow.lab642) : False:=by
  exact _c.completeState row5597 (by simpa only [same5597] using h) (close5597)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5598 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab293) : False:=by
  exact _c.finish FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab293 h 3000000000000001 41 313961187203767958270604627792219252208663320157864317899043685125644513594617419108610461482296927110531223781537732010742350396522496 156980593601884599671322396178887497007591575626536471249578746476498314381583242714093862855048321712145299100249378455533803329627207 [10372007634341405,11050902089066018,11867519504179064,12868499031849544,14124218259008622,15746098194606633,17921630175831087,20992656174270735,25655364848448569,33580029682634042,50031147797840670,104792263954850866]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5596 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab293 FermatRank64Midwindow.lab642) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5597 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5598 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5601 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab662 FermatRank64Midwindow.lab662) : False:=by
  exact _c.completeState row5601 (by simpa only [same5601] using h) (close5601)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5602 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab308) : False:=by
  exact _c.finish FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab308 h 3000000000000001 41 4905643550058874347978197309253425815760364377466629967172557580088195524915897173572038460660889486102050371586527062667849224945664 2452821775029446869959855551061906228562903773878235185525375769760369875438468189751060252974293938560503738488293419500232824367287 [10371905536604279,11050783290993340,11867378987217031,12868329463395054,14124008462016276,15745830207060869,17921273102908897,20992151833558451,25654588765921743,33578658570315355,50028006055542123,104778022421263022]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5600 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab308 FermatRank64Midwindow.lab662) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5601 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5602 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5604 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab171 FermatRank64Midwindow.lab839) : False:=by
  exact _c.finish FermatRank66Midwindow.lab171 FermatRank64Midwindow.lab839 h 2887385612654527 41 46748002378313211242831799755982186021026634796265649290917290155884014989518189670037719270690563926846782299484969639110604320422939444039909376 23374001189156702687556867217909888069143243168865538571601534934211226009371980142070358222784440410226814844019752955426014385284058545157319007 [9873000401632097,10508601715439282,11271443398638781,12203983438336534,13369933893267580,14869462873073189,16869622450672289,19671359132588158,23877277796561220,30895992558266999,44966705217860221,87447011275995855]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5605 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank66Midwindow.lab416) : False:=by
  exact _c.finish FermatRank60Midwindow.lab431 FermatRank66Midwindow.lab416 h 2887385612654527 42 38325340234834955843579666478542389185627846698958046618535606094439027538405446668531550473913199110172268528019742677092572069888 19162670117417573209470660006988283446071325538524687495675300240170404318488802295056362403594186349931693802439967308188036765857 [8446339946028456,8862500320244050,9346012977457038,9914668180521155,10593126530728314,11416589914051830,12437107816101384,13735026246822397,15441241408586208,17784374781195996,21202901994558447,26657647710736400,36739526839293292]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5603 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank64Midwindow.lab839) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5604 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5605 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5599 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank64Midwindow.lab866) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5600 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5603 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5595 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank62Midwindow.lab1883) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n5596 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5599 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5587 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab431 FermatRank60Midwindow.lab1499) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5588 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5595 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5610 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab756 FermatRank64Midwindow.lab756) : False:=by
  exact _c.finish FermatRank64Midwindow.lab756 FermatRank64Midwindow.lab756 h 3000000000000001 39 11413086518142873838581982362300338384039705760807043283915354041963870847050339274911552556320938458702827709835197665798487382915756700205056 5706543259071462145899544728260070130924407056228095244793841207871075730579856609502715282515852360970386793825373057473649916802970007784067 [8822239685187233,9297061809973791,9856207273134520,10524327364043831,11336719648518504,12345770934026408,13632723578150609,15330715917832551,17674094874899241,21117151345200025]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5611 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab277 FermatRank68Midwindow.lab277) : False:=by
  exact _c.finish FermatRank68Midwindow.lab277 FermatRank68Midwindow.lab277 h 3000000000000001 40 5706543259071436919290991181150169192019852880403521641957677020981935423525169637455776278160469229351413854917598832899243691457878350102528 2853271629535733049349630248477167882431506272242399173896430893176025785628757251513321980772056181147403656076077344760892961972922138476033 [7822699084782054,8159010650570365,8545743839013490,8995156769039252,9523831420990547,10154764483974462,10920801363716187,11870540707383800,13079065532608184,14668830040873267,16854014875144493]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5609 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab277 FermatRank64Midwindow.lab756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5610 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5611 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5613 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab374 FermatRank68Midwindow.lab374) : False:=by
  exact _c.finish FermatRank68Midwindow.lab374 FermatRank68Midwindow.lab374 h 3000000000000001 40 9356772518270252891498942011362887984772423510487804350228419456650153207618517253059460564920214626506901496098569989524553728 4678386259135150962713674993065503120125045559308382967289154433777140542995352842885827052200292330497498624316263759517953917 [7632896504167132,7947600883212878,8308175776270450,8725438490056536,9213897796418198,9793475469151895,10492290342242518,11351357691793687,12432940313898792,13836354342677630,15730350472127387]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5614 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab273 FermatRank64Midwindow.lab273) : False:=by
  exact _c.finish FermatRank64Midwindow.lab273 FermatRank64Midwindow.lab273 h 3000000000000001 41 4678386259135126445749471005681443992386211755243902175114209728325076603809258626529730282460107313253450748049284994762276864 2339193129567577101665580969952557809320920701508887526330253940562253832037413632575478285636395868613598793914507130711261183 [6910322331400676,7143087106635826,7405316786097662,7702984203781554,8043793517768447,8437856537273638,8898712960568381,9444917440133202,10102598373983151,10909761434675550,11923903734808585,13236346908250326]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5612 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab273 FermatRank68Midwindow.lab374) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5613 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5614 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5608 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab273 FermatRank64Midwindow.lab756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5609 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5612 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5617 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab729 FermatRank64Midwindow.lab729) : False:=by
  exact _c.finish FermatRank64Midwindow.lab729 FermatRank64Midwindow.lab729 h 3000000000000001 40 22291184605747800465980434301367848406327550314076256413897175863210685248145193896311626086564332927153960370771870441012670669757337305088 11145592302873962953970957547978035572928530271354676588629687701767421579920117282190006620684597347672437964762413011480767952737592595459 [7108047209277973,7366703320538810,7660119726188566,7995808227520915,8383613071589414,8836692432435858,9373041037249844,10017937251517680,10808043176792954,11798625749701445,13077073230312052]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5618 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab231 FermatRank68Midwindow.lab231) : False:=by
  exact _c.finish FermatRank68Midwindow.lab231 FermatRank68Midwindow.lab231 h 3000000000000001 41 11145592302873900232990217150683924203163775157038128206948587931605342624072596948155813043282166463576980185385935220506335334878668652544 5572796151436985337141451204359169922754463136188120672007126444426168689588392543231798817045851966189336854819824840265921224771012122241 [6487235923673890,6681399390120908,6898459074123048,7142718692551881,7419632664919729,7736218247026257,8101658462664804,8528207501605251,9032591759416822,9638254850970171,10379105929291136,11306093260583224]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5616 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab231 FermatRank64Midwindow.lab729) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5617 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5618 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5620 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab353 FermatRank68Midwindow.lab353) : False:=by
  exact _c.finish FermatRank68Midwindow.lab353 FermatRank68Midwindow.lab353 h 3000000000000001 41 18274946324746587678708871115943140595258639668921492871539881751269830483629916509881758915859794192396291984567519510790144 9137473162373352750956096862162246020809216637993942119423821645110715029577934755703733569343623564953325672089412625638909 [6359297474395194,6542447708250941,6746720393694115,6975993164353353,7235154654902277,7530456968645808,7870026655352171,8264624103185290,8728804662991138,9282753424486945,9955298427580153,10789091194467947]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5621 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab178 FermatRank64Midwindow.lab178) : False:=by
  exact _c.finish FermatRank64Midwindow.lab178 FermatRank64Midwindow.lab178 h 3000000000000001 42 9137473162373293839354435557971570297629319834460746435769940875634915241814958254940879457929897096198145992283759755395072 4568736581186679540143563027608001141218677711151985872678485955973781604624231210520218597434670679267092721459854156113791 [5882409355493168,6023566963368390,6179262068777993,6351862368735417,6544279239917664,6760133294836259,7003984357609975,7281657131436158,7600712472227413,7971146334437474,8406455945467918,8925319912182110,9554348482293919]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5619 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab178 FermatRank68Midwindow.lab353) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5620 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5621 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5615 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab178 FermatRank64Midwindow.lab729) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5616 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5619 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5607 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab178 FermatRank64Midwindow.lab756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n5608 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5615 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5625 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab290 FermatRank66Midwindow.lab290) : False:=by
  exact _c.finish FermatRank66Midwindow.lab290 FermatRank66Midwindow.lab290 h 3000000000000001 40 365218768580571962834623435593610828289270584345825385085291329342843867105610856797169681802270030678490486714726325305551596253304214406561792 182609384290286981945251634945320694691065141142025746029036228655515915889281289124529025945784110265517137047092434194378284876822369644410169 [7300521135088279,7579103128144686,7896277414179486,8260660150401307,8683638590138611,9180582524583110,9772752143350500,10490418880280435,11378205610810964,12504735091514527,13981271563188175]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5626 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab118 FermatRank66Midwindow.lab118) : False:=by
  exact _c.finish FermatRank66Midwindow.lab118 FermatRank66Midwindow.lab118 h 3000000000000001 41 299416720584648092527966144363612415512717552335609739207309422612804902643792552097902738077446868048220847875154239664785719296 149708360292324989260374644977601108023353623072915907084209362300356646744453440802971008116043553774153951299044063467050834119 [6509084050414938,6705158764378094,6924442162381308,7171314159279176,7451330748997794,7771647155996383,8141637852212197,8573829275148556,9085346125760913,9700234505634172,10453351800624228,11397212153107080]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5624 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab118 FermatRank66Midwindow.lab290) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5625 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5626 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5629 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab309 FermatRank66Midwindow.lab309) : False:=by
  exact _c.finish FermatRank66Midwindow.lab309 FermatRank66Midwindow.lab309 h 3000000000000001 40 5706543259071436919290991181150169192019852880403521641957677020981935423525169637455776278160469229351413854917598832899243691457878350102528 2853271629535734093005582033548236702086070055170826158320677898312488825115517410264468314511951252300500066643810982487831023892846881507529 [7300469288134802,7579045816043000,7896213567799253,8260588387067397,8683557086781851,9180488823072266,9772642841230105,10490289119054316,11378048187094630,12504538819186447,13981018025337133]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5630 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab140 FermatRank66Midwindow.lab140) : False:=by
  exact _c.finish FermatRank66Midwindow.lab140 FermatRank66Midwindow.lab140 h 3000000000000001 41 4678386259135126445749471005681443992386211755243902175114209728325076603809258626529730282460107313253450748049284994762276864 2339193129567577957284375471191221108987723532428265937869899620349100774255033410533005981803758437912037285712353536634119479 [6509043840624258,6705115028897849,6924394323549101,7171261498254685,7451272358638447,7771581873223397,8141564158543304,8573745146274369,9085248796605422,9700120089318473,10453214642248435,11397043673173322]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n5630
