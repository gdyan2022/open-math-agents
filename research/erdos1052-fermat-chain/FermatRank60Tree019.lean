import BinaryChildSieveClash01
import BinaryRank56Clash11
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree017
import FermatRank60Tree018

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n635 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank58Midwindow.lab89) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n636 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n645 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n619 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank58Midwindow.lab93) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n620 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n635 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n609 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set376 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n610 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n619 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n656 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab212 lab1204) : False:=by
  exact c.finish lab212 lab1204 h 1219767446077951 35 99141652156326157192325594020485078090497090967823026400241498914141990708382462377984 49570826078164156191575438438331732708886321038399198691000865394237183721479662147857 [1610046676500712,1625342198232659,1641885523427158,1659835838337780,1679380608993445]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n657 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab7 lab1273) : False:=by
  exact c.finish FermatRank58Midwindow.lab7 lab1273 h 281474439839743 36 48409009841956131441565231455314979536375532699132337109492919391670893900577374208 24204504920978736965778810108332491560357736882554018256901571678006331601662272871 [1298128376517392,1447506370342940,1648341539300004,1932755034867702,2366627197615497,3109754740260532,4675875082759728]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n655 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab7 FermatRank58Midwindow.lab70) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n656 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n657 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n661 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab225 lab1212) : False:=by
  exact c.finish lab225 lab1212 h 1219767446077951 34 20538540259304863293184730637273991809800211370791956103846157004244237636967636847387229249106608128 10269270129652623095802778259639680598959088155812609900805708611431458375066394930207884234264489597 [1823748364671176,1851530336858876,1881991376696572,1915538636696531]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n662 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab185 lab1280) : False:=by
  exact c.finish lab185 lab1280 h 281474439839743 35 10028584110988702779875356756481441313379009458394509816331131349728631658675603929388295531790336 5014292055494474925329611408121648367224627781877678616643093716893301200276790901742569344424091 [1420647307594632,1612602106894997,1882356615051345,2289230653809286,2973400095104254,4364871594814340]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n660 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab185 lab1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n661 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n662 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab219 lab1208) : False:=by
  exact c.finish lab219 lab1208 h 1219767446077951 35 1663320912823549705665600033209986579901137242538815963690554079446325632784525581927311212544 831660456411795811965865506660432848124524264444694216259292506191958118190015488178184232557 [1388803433971244,1394487220511182,1400566538046893,1407084162052830,1414089266720702,1421638667910047]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n665 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab102 lab1277) : False:=by
  exact c.finish lab102 lab1277 h 281474439839743 36 812168414464623879719531266215813759717352169208406232270778359104651187883069131800444928 406084207232324607772127480656132461442183571889801869297875194442289909442588216886556971 [1154020571249955,1266163297511196,1411383179840247,1606846286977130,1884081569846748,2307975989870871,3036756372022609]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n663 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab102 lab1283) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n664 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n665 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n659 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab102 lab1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n660 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n663 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n668 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab222 lab1223) : False:=by
  exact c.finish lab222 lab1223 h 200613794127871 35 612096198180462816154501755156337970787293057763336780781929403669960428385962153893328584704 306048099090240068360777219694969135881133520519789035340694299654698159998424235291268604163 [1236874455158022,1458449411547298,1800550507082597,2398256598977885,3708877592457601,8892520346013763]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n669 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab164 lab1305) : False:=by
  exact c.finish lab164 lab1305 h 200613794127871 36 298875096767804109450440310134930649798482938361004287491176466635722865422833082955726848 149437548383907179068181963378324678935516170053600071607785798759268581124342112508681189 [1049842249419273,1194288000158020,1397942283602532,1706594089209662,2229645437043886,3309365124410276,6845168076021742]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n667 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab164 lab1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n668 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n669 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n671 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab200 lab1218) : False:=by
  exact c.finish lab200 lab1218 h 200613794127871 36 49570826078163078596162797010242539045248545483911513200120749457070995354191231188992 24785413039082403212489661813527587754671112414375768698644292883526587207985883978003 [1032827859881015,1171702727037105,1366210475664911,1658153663219211,2145210417757200,3121145914405528,6063610400581309]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n672 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 lab1300) : False:=by
  exact c.finish FermatRank56Midwindow.set368 lab1300 h 200613794127871 37 24204504920978065720782615727657489768187766349566168554746459695835446950288687104 12102252460489527231279025462520925658386034457167365892536126051620634545236218709 [905763976324393,1003769943091934,1133416397499646,1312975134614924,1578140516586584,2009295075181306,2833306187455750,5036447763271593]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n670 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 lab1308) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n671 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n672 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n666 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 lab1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n667 c (admitChoice h (req 152470918411831 hp) (kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n670 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n658 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank58Midwindow.lab91) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n659 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n666 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n654 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set727) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n655 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n658 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n608 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set729) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n609 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n654 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n676 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab213 lab1205) : False:=by
  exact c.finish lab213 lab1205 h 1219767446077951 35 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384606149711685473822102318635812824837921525277803265131017095295033255805797600871 [1610022569200372,1625316908156370,1641858933878443,1659807815045507,1679350996491045,1700710770067740]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n677 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab8 lab1274) : False:=by
  exact c.finish FermatRank58Midwindow.lab8 lab1274 h 281474439839743 36 25989785829476589455653769821282122251267631403032870724770508457344494580221045747463749632 12994892914738655109468797120180627686855616694896923744579519427088322251635378235628060513 [1298113140415053,1447486884766010,1648315528433003,1932718189949248,2366570227714901,3109653203665630,4675637875101652]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n675 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab8 FermatRank58Midwindow.lab71) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n676 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n677 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n681 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab226 lab1213) : False:=by
  exact c.finish lab226 lab1213 h 1219767446077951 34 11026713091883522667687507491021009725348875899761397163440255726281970499698262147622640380302948572239757312 5513356545941864120718879470930889944992905653722984176781859483874950213887237266460206814367675006144712091 [1823716523464069,1851496523681282,1881955350106457,1915500110370471,1952624806094950]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n682 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab186 lab1281) : False:=by
  exact c.finish lab186 lab1281 h 281474439839743 35 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948191975737687328917984766757425364237848557856622777208560044198129800297619863155394056172173 [1420628538429503,1612577211729583,1882321666594986,2289177349145730,2973307267393212,4364664891559672]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n680 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab186 FermatRank58Midwindow.lab77) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n681 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n682 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n684 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab220 lab1209) : False:=by
  exact c.finish lab220 lab1209 h 1219767446077951 35 893002241341169476077211069452147838869346971355270199807081207436688121821589119490213436919776280576 446501120670595990704520860030161200213184112911108732650352684603541403991215622214772773081050684971 [1388785496793901,1394468604331821,1400547190150863,1407064023412414,1414068270955766,1421616740027626]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n685 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab17 lab1278) : False:=by
  exact c.finish FermatRank58Midwindow.lab17 lab1278 h 281474439839743 36 436036250654867908240825717505931561947923325857065527249551370818695371983197812251080779745984512 218018125327440755328815353335025151615862270676689714879529529985466487454807113744288698528402813 [1154008530147245,1266148388375251,1411364109814389,1606820820197147,1884045463188651,2307920060936202,3036656318926736]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n683 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab17 lab1284) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n684 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n685 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n683
