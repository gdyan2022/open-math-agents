import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets16
import FermatRank62Extra012
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets23
import FermatRank62Tree007

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n303 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab517 FermatRank60Midwindow.lab757) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n304 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n305 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n307 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab652 FermatRank60Midwindow.lab652) : False:=by
  exact c.finish FermatRank60Midwindow.lab652 FermatRank60Midwindow.lab652 h 3000000000000001 34 162187239580481689915493659238632162963110952841927661645005731524367056108347185100106428058414293391264409684172805708984614912 81093619790240955874829776118773321083291972074719831683653605785757725903917626558156803764053115422313641113502589152235209273 [24858056122861723,31901549694972538,45642615541716844,84292766414349632,871269721050531538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab359) : False:=by
  exact c.finish FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab359 h 3000000000000001 35 132965705964673488428330650389129119374757899325365774581259663052369002848506022999780637327761076475138834169856 66482852982336889651671875520389848734003729901195860357569738973854207272528502328185543721314172622781638036423 [15999310697592389,18336146651734714,21697285576428383,26945229942688546,36288679009288951,57589579184215263]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab652) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n307 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n302 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab757) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n303 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n306 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab768) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n297 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n302 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n313 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab770 FermatRank60Midwindow.lab770) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n314 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab585 lab585) : False:=by
  exact c.completeState row314 (by simpa only [same314] using h) (close314)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab585 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n313 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n314 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n316 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1086 lab1086) : False:=by
  exact c.finish lab1086 lab1086 h 3000000000000001 33 332159466660826500946931014120718669748451231420267851048971738161903730909895035085017964663632472865309511033185906092000491339776 166079733330413444622293332549843404245636889170930001133033863039974770443142219187148883178548165850478526819571012040524676077911 [28229020289681607,38292333367462445,61710812635180880,177504550450902300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n317 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab512 lab512) : False:=by
  exact c.finish lab512 lab512 h 3000000000000001 34 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907825922944614636018403584082343439905287690100377365136665775923137716931793222333626661140085874170017961 [17095408131750842,19933496737957207,24202609295895780,31349922921218909,45766253613992803]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n315 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab512 lab1086) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n316 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n317 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n311 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab512 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n312 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n315 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n320 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1147 lab1147) : False:=by
  exact c.finish lab1147 lab1147 h 3000000000000001 33 32042780189803277195004850253385871178210452670852362821732896197736164232398936113021205828794088869400231992193817563002234148596219904 16021390094901664261871660159011843621564398234238602146140346414408707582122672361624538749353228192702861661078824149064204527601516913 [20600774103969094,25225686751087617,33147462125140421,49843694138753092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n321 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab575 lab575) : False:=by
  exact c.finish lab575 lab575 h 3000000000000001 34 26269581380314613501536722846523713962832088994791615237459698696324861419217627255540277264433742869444552193791599050752 13134790690157338559421764942697411210067818397083705769164521928056574755733179571051104825608063916506497313688125906063 [14039666432906518,15801747452418998,18233168473877149,21804728761528267,27563987809868875]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n319 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab575 lab1147) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n320 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n321 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n323 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1005 lab1005) : False:=by
  exact c.finish lab1005 lab1005 h 3000000000000001 34 2594995833287707038647898547818114607409775245470842586320091704389872897733554961601702848934628694260230554946764891343753838592 1297497916643857163562962095773942870946025896286679859040459614816014029100197062327891707442823682170400486590371928544212129833 [12105388535350586,13331538403400133,14939309786522510,17139698742851227,20334389150758134]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n324 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab483) : False:=by
  exact c.finish FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab483 h 3000000000000001 35 2127451295434775814853290406226065909996126389205852393300154608837904045576096367996490197244177223602221346717696 1063725647717391767149804463737793886977699456493677573280079942632981629427756929440440753520496795577477840704983 [9645872549377513,10318158493411739,11141766723504969,12174267175283986,13506674014635981,15291858105686119]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n322 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab483 lab1005) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n323 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n324 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n318 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab483 lab1147) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n319 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n322 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab483 FermatRank60Midwindow.lab770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n311 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n318 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n328 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab686 lab1416) : False:=by
  exact c.finish lab686 lab1416 h 1219767446077951 33 840626604170067632049175131088758846810626847833331687598710358282395565414964072177288872461879771822225670201331169624064 420313302085034880756065559332728314339102425986477372463645557095693230833532772255940652001883092056338364874816102437521 [13027077019401384,18676785967587530,34693913377084831,407055167522027971]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n329 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab581 lab1854) : False:=by
  exact c.finish lab581 lab1854 h 1219767446077951 34 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539338353905076815130179207688647419105719387528646019105384142119381813407520934480929229281226383063870015831 [9570005364716205,12074914202475078,16726688750842867,28354993393869154,109707883198871553]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab581 FermatRank60Midwindow.lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n328 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n329 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab682 lab1412) : False:=by
  exact c.finish lab682 lab1412 h 1219767446077951 34 68078441453912826075305292999234109119876044454587276585604947482812929458435083775887686311813671155271083094966272 34039220726956540343327513501926053466025130657579989321507641476450498441348699332523089083629708305543817168857161 [9090981261641336,11300820673999182,15235820756050612,24209575068904729,65124420742460209]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab489 lab1850) : False:=by
  exact c.finish FermatRank60Midwindow.lab489 lab1850 h 1219767446077951 35 531862823858693953713322601556516477499031597301463098325038652209476011394024091999122549311044305900555336679424 265931411929348242571068263470024402687038025695206943661578922812382864987502664643833930646717748321858343435871 [7353633146882193,8630046860036088,10577278101091237,13912638967269690,20942571538808238,45426321783378664]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n330 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab489 lab1874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n331 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n326 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab489 FermatRank60Midwindow.lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n327 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n330 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n334 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab568 FermatRank60Midwindow.lab1358) : False:=by
  exact c.finish lab568 FermatRank60Midwindow.lab1358 h 980794302729343 35 51307776133426979495188911809616628833656423817952373510663474016259494959409428233477104032097154041883891003499216896 25653888066713622953455693066714375690774349323489925854365466415446809884154155517756958913455722381604445119293335593 [6740589895938330,8147923910276836,10465358561702705,14997573075457992,27825230946592568,317409955720339889]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab3 lab1864) : False:=by
  exact c.finish FermatRank58Midwindow.lab3 lab1864 h 980794302729343 36 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698036551619679050251847703006849063869041482477991765366055485426952019126568244344084491311397799713 [5625695389980871,6506027132039381,7798084043706123,9878868424046177,13787862975306474,23822331449048064,106489383295468729]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab3 FermatRank60Midwindow.lab1358) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n334 c (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n335 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n325 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab3 FermatRank60Midwindow.lab1359) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n326 c (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n333 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n325
