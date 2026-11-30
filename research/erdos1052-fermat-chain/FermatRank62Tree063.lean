import BinaryChildSieveClash01
import BinaryChildSieveSets11
import BinaryChildSieveSets13
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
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
import FermatRank62Sets16
import FermatRank62Sets20
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank62Tree061
import FermatRank62Tree062

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2066 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab205 lab1017) : False:=by
  exact c.finish lab205 lab1017 h 562956395855863 33 2028833744296681959797758826115017429381751533567070068414871565843770543612359981158239183488221037266468864 1014416872148351480291593228904032413471746535718364698384426129480834588199959244497532851045855454253089671 [3188048075273414,3731854658530806,4559837206474322]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2067 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab119 lab1305) : False:=by
  exact c.finish lab119 lab1305 h 281474439839743 34 15850263627317827810919990829023573667044933855992734909491184108154457371971562352798743621001726853644288 7925131813659034195292085987771983045254940036448129443534145539925931391346551578019325745713484126353799 [2240043709276434,2838574207533718,3963911389446730,6858234275515689,31011167701322893]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2065 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab119 lab1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2066 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2067 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2070 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab270 lab1029) : False:=by
  exact c.finish lab270 lab1029 h 562956395855863 33 32461339908746911356764141217840278870108024537073121094637945053500328697797759698531826935811536596263501824 16230669954373647429750443497473683661269735625378774259987333753340903296503630487368963932459720971420606951 [2793263552898117,3187949201052599,3752361298918943]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2071 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab175 lab1683) : False:=by
  exact c.finish lab175 lab1683 h 562956395855863 34 63401054509271311243679963316094294668179735423970939637964736432617829487886249411194974484006907414577152 31700527254636159425296783052832317364701754393549408665450137441550172636374344272711765657414300145007161 [2139361912084930,2337730894128225,2593210485448863,2934611277824953,3414040046020014]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2069 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab175 lab1687) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2070 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2071 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2072 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab64 lab1946) : False:=by
  exact c.finish lab64 lab1946 h 245191092879871 35 495320738353682119091249713406986677095154182999772965921599503379826792874111323524960738156303964176384 247660369176846190994944051574353103963802869421346020851749377322428373116613732128845658625928790295609 [1689213394111753,2043115564719096,2626802954114822,3771650883681182,7036025019132423,91618382635749407]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2068 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab64 lab1950) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2069 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2072 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2064 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab64 FermatRank60Midwindow.lab1458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2065 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2068 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2075 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab191 lab1013) : False:=by
  exact c.finish lab191 lab1013 h 562956395855863 34 164305814966666587824545463728200964615050020891553978390425163853108974506164279528250540130851356672 82152907483334683100613596113462253055110838249621719559744339211591490115943369533222732652884196951 [2010669663910121,2180599553826265,2395726725192398,2676849151232306]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2076 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab86 lab1301) : False:=by
  exact c.finish lab86 lab1301 h 281474439839743 35 1283639179427082717379261435376570036055078288215265456175196592602413863329408433814457344772276224 641819589713555309859812741249967379973416673588638696230296794571886739785476343165322076082476119 [1610164978771419,1869756854162271,2255413692623516,2888414675492148,4119042340069279,7550397485671146]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2074 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab86 lab1308) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2075 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2076 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2078 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab151 lab1685) : False:=by
  exact c.finish lab151 lab1685 h 245191092879871 35 5134556717708330869517045741506280144220313152861061824700786370409655453317633735257829379089104896 2567278358854223073281963733109400879798691387606338144132517309496296845680540465489569299684897641 [1558935538175081,1850565186499486,2308610294288660,3132383668966762,5050990032544984,14570469360913565]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2079 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 lab1944) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s470 lab1944 h 245191092879871 36 40113724357096334918101919855517813626721196506727045505474893518825433229044013556701792024133632 20056862178548714576773748590876932703909784164712196743932221935152334842917504930423962899258729 [1319728841441060,1508628538812417,1778109904098905,2193714840940926,2918503199717581,4501840178756581,10685201369825789]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2077 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 lab1948) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2078 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2079 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2073 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 lab1952) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2074 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2077 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2063 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatRank60Midwindow.lab1458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n2064 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2073 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2039 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatRank60Midwindow.lab1460) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2040 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2063 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2027 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatWindowSuccessorSieve.s1237) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n2028 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2039 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1909 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1910 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2027 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2084 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab378 lab933) : False:=by
  exact c.finish lab378 lab933 h 1219767446077951 33 47358649476372128060612689495446728588085632892714778273748409609394366373985937297669398093951789740222960712187641856 23679324738186184012899838670965455206815047372643318331876897721774940152571583085703597482366715943813718310820715523 [6512759006161343,7534466805323595,9044967616282305,11505309561812984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2085 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab97 lab764) : False:=by
  exact c.finish lab97 lab764 h 1219767446077951 34 88212358721293747537979277773661033414463760131438781085886824148510333847228320869932692672967519127247781888 44106179360647253950911012359401484986331421500707353938437896868960677517647175630582533313745516087695842307 [3944453994141560,4230840267679552,4584500534111577,5032294158805537,5617573756613921]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2083 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab97 lab933) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2084 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2085 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2088 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab426 lab973) : False:=by
  exact c.finish lab426 lab973 h 1219767446077951 33 757738391621954048969803031927147657409370126283436452379974553750309861983774996762710369503228635843567371395002269696 378869195810979498483039446128171764223305745232861324755093576200570002351751576789481753084327176893089125743428104163 [5053634952297302,5604080619707457,6339084012347641,7370159823945982]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2089 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab225 lab850) : False:=by
  exact c.finish lab225 lab850 h 1219767446077951 34 1411397739540699960607668444378576534631420162103020497374189186376165341555653133918923082767480306035964510208 705698869770357095635274802100762768049582897012684958884492670955914813410321801130237476493606701419080708067 [3372121421547807,3562620222859079,3790114408721707,4066539877274169,4409585794574566]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2087 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab225 lab973) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2088 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2089 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2091 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab311 lab1665) : False:=by
  exact c.finish lab311 lab1665 h 721835618979967 34 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068322350942791935269101328692406715867587484105381910217414727937550323913717841040245443018923760764104893 [3205005892488762,3577992921682090,4082835157593823,4804463044020915,5920690005601208]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2092 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s535 lab1651) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s535 lab1651 h 721835618979967 35 2756636210040429610561852430426907294201992504107461908933963254640947932725885027185396646030234972726493184 1378318105020234323816298372947326431023632311689203760929536240226439049727438446865447139373589746900840637 [2471554999178980,2661288083135406,2897173679116231,3198383408162465,3596413935834947,4146888038447134]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2090 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s535 lab1665) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2091 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2092 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2086 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s535 lab1670) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n2087 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2090 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2082 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s535 FermatWindowSuccessorSieve.s1037) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2083 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2086 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2097 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab401 lab957) : False:=by
  exact c.finish lab401 lab957 h 1219767446077951 32 9810987690250129495527594126810399044740894209895836283389992083860326867017713936316479595204681045142578835548332638608005269553152 4905493845125074418452412970489318903220627703386313211108405328951766297605396705311655943509934766664599989597505431117899884005383 [16232122579750592,26919742413116205,90431505122667202]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2097
