import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank62Tree021

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n750 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab288 lab1797) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n751 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n752 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n754 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab454 lab1287) : False:=by
  exact c.finish lab454 lab1287 h 828652498124287 37 26613946779787613174299704887146350718458230613446332010770075199515408457874166799242683744256 13306973389894052057129463214234328670982288343637510429997803026768154806028835536739467912877 [2005776902767446,2088174432743248,2182975701228122,2293209477725704,2422978000232772,2577978789836792,2766363630404637,3000219552709403]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n755 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 lab1801) : False:=by
  exact c.finish FermatRank56Midwindow.set370 lab1801 h 828652498124287 38 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1764047146972517,1819559149082997,1882075681603843,1953011771293192,2034191107641392,2128005051725663,2237652153746067,2367510118825890,2523734343749106]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n753 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 lab1804) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n754 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n755 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n749 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1291) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n750 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n753 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n745 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1295) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n746 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n749 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n741 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1301) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n742 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n745 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n737 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank58Midwindow.lab85) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n738 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n741 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n727 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n728 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n737 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n663 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n664 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n727 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n759 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53) : False:=by
  exact c.finish FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53 h 1219767446077951 36 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [6108158605313514,6898008557105816,7992290215093152,9609025162327299,12239700938765419,17273904220089640,30775980854470893]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n762 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab731) : False:=by
  exact c.finish FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab731 h 1219767446077951 35 257398226916799192930311032881283720021619346525482215857166442517034087123826945148663583777819188148567324496825942016 128699113458400270863077371405683369314578937896210455310050598223219064274916942188417258585579023458333308406752739221 [6679245034821939,7691812103116500,9165504738511982,11508191784151097,15809877001168280,26293390199038032]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n763 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank60Midwindow.lab1260) : False:=by
  exact c.finish FermatRank60Midwindow.lab442 FermatRank60Midwindow.lab1260 h 1219767446077951 36 981881330076137116935132188234446648540592896094886155367069146119879179409444074143856080450048019243203551035392 490940665038072650345095940128877032906413738330762047173418046931138387715311339672338963534562788359738401186789 [4319255357096606,4657388155168222,5078330866818623,5616749004511824,6329794495096602,7318867507483702,8782716707683917]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n761 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n762 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n763 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n765 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab721) : False:=by
  exact c.finish FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab721 h 1219767446077951 36 479441558787225173656476722809083238284325872595388844343212326088983727849697592013820230547001935818357997568 239720779393614694653172614690005246516198125853760838952505416686035556597456518832677342179367484655225143189 [4094243273209670,4389812743244148,4753132879273956,5210513896698560,5803914715802103,6604609446273456,7744207358298244]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n766 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252) : False:=by
  exact c.finish FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252 h 1219767446077951 37 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293389369770956877625310451950821242335549193238924055172739678209911986870557211001326470652901 [3112515641558482,3252719482858556,3415355985641244,3606277161845686,3833564366838280,4108701641284625,4448577296887953,4879086776294925]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n764 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1264) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n765 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n766 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n761 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n764 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n758 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab75) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n759 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n760 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n769 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191) : False:=by
  exact c.finish FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191 h 1219767446077951 36 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146694079417146175481033104052160931275968073080316532114936233714804263891776006263696254531583 [3408037549741685,3592162131995547,3810118450945166,4072174390193438,4393220546196767,4795701663797476,5315102801555089]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n770 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201) : False:=by
  exact c.finish FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201 h 1219767446077951 37 111626983434250305087417949406977487403832230494900404138100969489628275756495449302730785399267917824 55813491717126020329979977870625013440901968179732920445316406594416322612157616099740559979841050493 [2379732501582899,2444300903122560,2516481302493866,2597704086954896,2689781974950323,2795046906139568,2916550282472285,3058363623490049]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n768 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1221) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n769 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n770 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n773 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245) : False:=by
  exact c.finish FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245 h 1219767446077951 36 239717121600619413314241256893175451303855687523165565275163365751923627785508807164027363391125004698047741952 119858560800311265331083986590236475416243085747154922244283769939665181709127390622054689409742570864987140361 [2768319924658771,2872513993518221,2991740901751081,3129506934339875,3290500715704203,3481137454916264,3710434300936141]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n774 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242) : False:=by
  exact c.finish FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242 h 1219767446077951 37 446507933737001220349671797627909949615328921979601616552403877958513103025981797210923141597071671296 223253966868504306590267751269606753642601467527996489131741192021352586517266625362369615256230621449 [2234704655476175,2287577845970528,2346262654440652,2411772989434826,2485373173961771,2568660342049073,2663681661326891,2773104856020226]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1245) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n773 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n774 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n777 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab459 lab998) : False:=by
  exact c.finish lab459 lab998 h 1219767446077951 36 1828924403332615561128527537571270897996238222486071946499680809360442077063360565238266870677955382607872 914462201666320235474651548559461416325150471857950852086022547604174015966025020960604389328373335979499 [2643185557744988,2734353480917618,2837998925635963,2956871628377893,3094593348013804,3256033312037463,3447895916293270]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n778 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab314 lab1789) : False:=by
  exact c.finish FermatRank60Midwindow.lab314 lab1789 h 1219767446077951 37 6976686464640644067963621837936092962739514405931275258631310593101767234780965581420674087454244864 3488343232320380340194615484589895930983279980610524112015405447867073322350973658299120406678497691 [2213635449595646,2264897711232118,2321735622053247,2385111169419568,2456221144882803,2536573439220202,2628095153783777,2733289163639304]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n776 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab314 FermatRank60Midwindow.lab1268) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n777 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n778 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n781 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab462 lab1001) : False:=by
  exact c.finish lab462 lab1001 h 1219767446077951 36 7671064940595602778503627564945331812549213961526221509491397217423739645595161472221123688752030973093727961088 3835532470297858516909748014554633776032309920352464505294039193549937531717805690017884208776413892442260116459 [2417028352355803,2486767874513209,2565134463117851,2653834464761456,2755055985940759,2871651826752815,3007412621474574]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n782 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab298 lab1792) : False:=by
  exact c.finish lab298 lab1792 h 1219767446077951 37 29262343945388111976836090929342706457990196230855171542378340545889114719910743062015059007705689050054656 14631171972694319188269431910518068269616341658083820946186656420021182357814213188035648716474568217618331 [2056814850532883,2096783934524625,2140761476993097,2189382317955363,2243422826103883,2303842666476291,2371842287619539,2448943492304435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n780 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab298 lab1798) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n781 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n782 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n784 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab455 lab1288) : False:=by
  exact c.finish lab455 lab1288 h 828652498124287 37 14288471901036059071316621387275553890595611113172437082028756323128453727057504415923959927171526426624 7144235950518161325686446118792662218970956440796049276871279664442273209163356251755216001155541373931 [2005741511015872,2088135007984911,2182931384556624,2293159134018045,2422920094599570,2577911190333401,2766283279565559,3000121892674613]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n784
