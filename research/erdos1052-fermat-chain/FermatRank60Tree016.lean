import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree014
import FermatRank60Tree015

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n520 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n521 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n530 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n518 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n519 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n520 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n559 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52) : False:=by
  exact c.finish FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52 h 1219767446077951 34 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238963823923367353001548312730462086595160041990051753325055412246903286665579254004757589 [5769135074463326,6504253892455311,7522731087642516,9027515618814525]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n562 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab479 lab730) : False:=by
  exact c.finish lab479 lab730 h 1219767446077951 33 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600620669381064741616722290340186780575887967942473804315277374930190935510048459500003847169763492307 [6297965096215036,7239885690923618,8610798055210006]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n563 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab441 lab1259) : False:=by
  exact c.finish lab441 lab1259 h 1219767446077951 34 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365164804954897452423216838557666143475922156733333370024606369619726419093017405098017295363 [4079456040472438,4391441896696134,4779837903150715,5276632304416420,5934564437073382]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n561 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n562 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n563 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n565 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab471 lab720) : False:=by
  exact c.finish lab471 lab720 h 1219767446077951 34 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005146274317213010494782549379506696261609591544298698510400257132392624225640277174174163 [3866928460989836,4139135280172961,4473740399536405,4894976748347813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n566 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab16 lab1251) : False:=by
  exact c.finish FermatRank58Midwindow.lab16 lab1251 h 1219767446077951 35 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [2944352173377213,3072103194494539,3220295070953705,3394260396016438,3601363308915382,3852068777203668]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n564 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab16 lab1263) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n565 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n566 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n560 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n561 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n564 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n558 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab74) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n559 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n560 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n569 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab274 lab1190) : False:=by
  exact c.finish lab274 lab1190 h 1219767446077951 34 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060297879032970089672230871540671667731422209315982925588385935675767198134482590549561 [3218801314451721,3387008873372825,3586124643228101,3825529598537763]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n570 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab204 lab1200) : False:=by
  exact c.finish lab204 lab1200 h 1219767446077951 35 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317907974142001412553252153909561399920229972722475317279977256028274178897726111531 [2251145439999408,2308557428338765,2372737900149181,2444958767680690,2526831924275207,2620430974808796]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n568 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab204 lab1219) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n569 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n570 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n573 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab459 lab1244) : False:=by
  exact c.finish lab459 lab1244 h 1219767446077951 34 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335295272158833092358328393060829494543384989183559408816122359950310397583908047410073298687 [2614589816339385,2708442690313560,2815836791777465,2939930597120765]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n574 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab270 lab1241) : False:=by
  exact c.finish lab270 lab1241 h 1219767446077951 35 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271632316160323848887223782251073791559468129461511659080276765735802870998151587583 [2113951367708378,2160534874825502,2212238773811659,2269956400908085,2334801733356993,2408181991175891]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n572 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab270 lab1244) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n573 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n574 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n576 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab302 lab1267) : False:=by
  exact c.finish lab302 lab1267 h 323137607512171 35 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369255963925860511459027298277837798094523114725575599368084778294531385855324797 [2094020257866140,2496401575997403,3135407764516013,4306695964958291,7150051360301326,24174513405840116]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n577 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 lab1291) : False:=by
  exact c.finish FermatRank56Midwindow.set370 lab1291 h 281474439839743 36 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1671202560289753,1945670874803724,2355233909437934,3032192789415807,4365327402116518,8205894696710322,133302738900516907]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n575 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 lab1295) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n576 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n577 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n571 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 lab1301) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n572 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n567 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank58Midwindow.lab85) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n568 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n571 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n557 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n558 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n567 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n517 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n518 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n557 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n581 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53) : False:=by
  exact c.finish FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53 h 1219767446077951 34 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [5768816460573875,6503836639556912,7522155496558261,9026660000974129,11474719630092580]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n584 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab480 lab731) : False:=by
  exact c.finish lab480 lab731 h 1219767446077951 33 257398226916799192930311032881283720021619346525482215857166442517034087123826945148663583777819188148567324496825942016 128699113458400270863077371405683369314578937896210455310050598223219064274916942188417258585579023458333308406752739221 [6297573889974971,7239352567639059,8610019602844589,10788929797641653]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n585 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab442 lab1260) : False:=by
  exact c.finish lab442 lab1260 h 1219767446077951 34 981881330076137116935132188234446648540592896094886155367069146119879179409444074143856080450048019243203551035392 490940665038072650345095940128877032906413738330762047173418046931138387715311339672338963534562788359738401186789 [4079296726146795,4391251689158609,4779605521711645,5276339973935350,5934182339153064]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n583 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab442 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n584 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n585 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n587 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab472 lab721) : False:=by
  exact c.finish lab472 lab721 h 1219767446077951 34 479441558787225173656476722809083238284325872595388844343212326088983727849697592013820230547001935818357997568 239720779393614694653172614690005246516198125853760838952505416686035556597456518832677342179367484655225143189 [3866785313586910,4138966300773054,4473536827551959,4894725175686526,5441170046064471]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n588 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab18 lab1252) : False:=by
  exact c.finish FermatRank58Midwindow.lab18 lab1252 h 1219767446077951 35 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293389369770956877625310451950821242335549193238924055172739678209911986870557211001326470652901 [2944271552825591,3072012844921970,3220192786461744,3394143211148881,3601227132484445,3851907788704336]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n586 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab18 lab1264) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n587 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n588 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n582 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n583 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n586 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n582
