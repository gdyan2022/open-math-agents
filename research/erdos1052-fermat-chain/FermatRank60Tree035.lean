import BinaryChildSieveClash01
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets13
import FermatRank60Sets14
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Tree034

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1168 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab193 lab1122) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1170 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab260 lab736) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1172 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab385 lab737) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1174 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab446 lab1116) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1175 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab136 lab1113) : False:=by
  exact c.finish lab136 lab1113 h 562956395855863 32 94717298952744256121225378990893457176171265785429556547496819218788732747971874595338796187903579480445921424375283712 47358649476372289718585517483475479364319540467791798442022526039500372471657144807947678342934453191409484819030408937 [9374587326147251,18935378743486846]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1173 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab136 lab1116) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1174 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1175 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1171 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab136 lab1117) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1172 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1173 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1169 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab136 lab1120) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1170 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1171 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1167 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab136 lab1122) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1168 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1169 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1177 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab181 lab1459) : False:=by
  exact c.finish lab181 lab1459 h 180458904744991 32 34855630169694967063973912952727115469787457193347664071545438289448977069958296000310154721563126561330317214342971392 17427815084847596970772034453893910969261995049620224376640976486955714317891525501469700132706988541112766836091632583 [4916220517804103,32036794750683177]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1178 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s524 lab1456) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s524 lab1456 h 180458904744991 33 2822795479081399921215336888757153069262840324206040994748378372752330683111306267837846165534960612071929020416 1411397739540718404320023058797981394475104917300190854797229965468062620506243475760219857596364569733303952023 [2525311852046470,4251776860038489,15618408612386582]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1176 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s524 lab1459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n1177 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1178 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1166 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s524 FermatWindowSuccessorSieve.s1236) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1167 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1176 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1164 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s524 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1165 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1166 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1180 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab67 lab1118) : False:=by
  exact c.finish lab67 lab1118 h 180458904744991 33 80227448714192669836203839711035627253442393013454091010949787037650866458088027113403584048267264 40113724357096902971403788324862717889066690875684475804962292964320477345475673846489685375805251 [2330332205499102,3712450636118639,10070770275135388]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1182 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab117 lab1121) : False:=by
  exact c.finish lab117 lab1121 h 152470918411831 33 1345993236206932687458676438861422302126489771143610190974362942284668719154497777895428424751934313857024 672996618103478204703483220302872232532485625096825084519093172436315254702267311673185319417447161987351 [1872433758467917,2891872778631966,6878394105842278]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1183 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s470 lab1458) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s470 lab1458 h 152470918411831 34 40113724357096334918101919855517813626721196506727045505474893518825433229044013556701792024133632 20056862178548714576773748590876932703909784164712196743932221935152334842917504930423962899258729 [1246410572472112,1592686914448225,2259715400001129,4077634179321946]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1181 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s470 lab1460) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1182 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1183 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1179 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatWindowSuccessorSieve.s1237) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1180 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1181 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1163 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s470 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1164 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1179 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1186 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s535 FermatWindowSuccessorSieve.s1037) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s535 FermatWindowSuccessorSieve.s1037 h 180458904744991 33 2756636210040429610561852430426907294201992504107461908933963254640947932725885027185396646030234972726493184 1378318105020234323816298372947326431023632311689203760929536240226439049727438446865447139373589746900840637 [2330323284940181,3712427288603821,10070592926426601]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1188 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab125 lab1109) : False:=by
  exact c.finish lab125 lab1109 h 152470918411831 33 46248681129269656309192079585397195886802375871791775657957431259174185912095641892255271576124794668186485070495744 23124340564635235702036567152017327174872944006002275175461388781571843022545288987538082274223751259565382183663337 [1872427999168686,2891858611620198,6878311372763199]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1189 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s493 lab1440) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s493 lab1440 h 152470918411831 34 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510126201786480553204050377728051390064550474017729419850422785243543263295857027460749408126249623 [1246408095537954,1592682747503478,2259706749767366,4077605104054023,28739100907222959]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1187 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1228) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1188 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1189 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1185 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1186 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1187 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1191 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab52 lab1104) : False:=by
  exact c.finish lab52 lab1104 h 180458904744991 34 39173558942476889568458906108904114869844918463600630376440325701977962137738294488966593773568 19586779471239000495697800722711027341455753886301523098686012936269723040427966689062973296451 [1198374588169357,1445445261253913,1850897753458106,2638863908617439]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1193 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab76 lab1108) : False:=by
  exact c.finish lab76 lab1108 h 152470918411831 34 657223259866666351298181854912803858460200083566215913561700655412435898024657118113002160523405426688 328611629933343636939061905672287206800304697208613034380996267727863038186609005881705323790626998551 [1068013165558868,1305576730754768,1709624726836229,2549566400530581]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1194 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set350 lab1439) : False:=by
  exact c.finish FermatRank56Midwindow.set350 lab1439 h 152470918411831 35 19586779471238444784229453054452057434922459231800315188220162850988981068869147244483296886784 9793389735619628710286329283320494125990695806978488498080078369626366448997649890241364743529 [843596631168641,973364309707702,1163128102551543,1467005691239548,2032185642081409,3449907986624297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1192 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set350 lab1441) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1193 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1194 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1190 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1229) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n1191 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1192 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1184 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1185 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1190 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1162 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n1163 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1184 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1162
