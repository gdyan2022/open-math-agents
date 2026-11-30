import BinaryChildSieveClash01
import BinaryChildSieveSets09
import BinaryChildSieveSets12
import BinaryChildSieveSets20
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Sets00
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets11
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank62Sets24
import FermatRank62Tree041
import FermatRank62Tree046
import FermatRank62Tree051
import FermatRank62Tree058
import FermatRank62Tree063
import FermatRank62Tree064

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2130 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab88 lab1241) : False:=by
  exact c.finish lab88 lab1241 h 281474439839743 35 44106179360646873768989638886830516707231880065719390542943412074255166923614160434966346336483759563623890944 22053089680323916251562109913470129011468368061413725370598772473678838439714158761791614746641791602600944553 [1610160963234534,1869751280225342,2255405336422658,2888400542341880,4119012671289542,7550294474471494]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab88 lab1261) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2129 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2130 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2132 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab155 lab1663) : False:=by
  exact c.finish lab155 lab1663 h 245191092879871 35 176424717442587495075958555547322066828927520262877562171773648297020667694456641739865385345935038254495563776 88212358721295728017565720157688837565064191322406966802526828101739245274313217152665068777555203481401660567 [1558931774091865,1850559726399806,2308601539258168,3132367047489747,5050945419744377,14570085754032180]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 lab1932) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s493 lab1932 h 245191092879871 36 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510126201786480553204050377728051390064550474017729419850422785243543263295857027460749408126249623 [1319726218804893,1508625013743818,1778104863187696,2193706935668591,2918488770585257,4501804739302181,10684995065765023]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 lab1935) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2132 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2133 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2127 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 lab1938) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2128 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2131 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2117 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatRank60Midwindow.lab1440) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n2118 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2127 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2093 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1228) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2094 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2117 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2081 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n2082 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2093 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2136 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab92 lab929) : False:=by
  exact c.finish lab92 lab929 h 281474439839743 35 1253553886159260466190684995484931675835037390835220172046090422463294788407625423646931000754176 626776943079644542623123359784972245525757817147156655576499013815714893805634524670158814372861 [1533048004360211,1763703665604731,2098583249053831,2628946983584697,3596515719230147,5920975062327327]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab52 lab1669) : False:=by
  exact c.finish FermatRank60Midwindow.lab52 lab1669 h 245191092879871 36 39173558942476889568458906108904114869844918463600630376440325701977962137738294488966593773568 19586779471239000495697800722711027341455753886301523098686012936269723040427966689062973296451 [1268867211002849,1440725768275842,1681931014477116,2045064745780465,2653849271578949,3884952632162529,7690229969403476]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab52 FermatRank60Midwindow.lab1104) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2136 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2137 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab126 lab952) : False:=by
  exact c.finish lab126 lab952 h 281474439839743 34 259690719269975290854113129742722230960864196296584968757103560428002629582382077588254615486492292770108014592 129845359634990207893798017612958141289818248185386230020712189367435918785962257182290073684267064093345445881 [1722848595914580,2039298205791043,2533787055595885,3415377092039619,5430969010537034]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2142 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab67 lab1674) : False:=by
  exact c.finish lab67 lab1674 h 245191092879871 35 8115334977186727839191035304460069717527006134268280273659486263375082174449439924632956733952884149065875456 4057667488593466481952803365762341602188581738796590825359558977806134620278271629369565720477959669993843271 [1384702593224754,1603945010065909,1927650867446316,2453831346385965,3458902863960150,6142596840361712]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2140 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab67 FermatRank60Midwindow.lab1108) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2141 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2142 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab99 lab935) : False:=by
  exact c.finish lab99 lab935 h 281474439839743 35 21031144315733323241541819357209723470726402674118909233974420973197948736789027779616069136748973654016 10515572157866938110765597832673458779492347072718142102461120426425053314345715879704469868688009585961 [1331133251098114,1495118969550812,1719829838343712,2046660751279472,2565693360241421,3517088122652344]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2145 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab76 lab1671) : False:=by
  exact c.finish FermatRank60Midwindow.lab76 lab1671 h 245191092879871 36 657223259866666351298181854912803858460200083566215913561700655412435898024657118113002160523405426688 328611629933343636939061905672287206800304697208613034380996267727863038186609005881705323790626998551 [1130837469415272,1260972170291537,1435937522811621,1683719959209209,2061721865720430,2709184986778475,4073815317948012]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2143 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab76 lab1676) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n2144 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2145 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab76 FermatRank60Midwindow.lab1108) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n2140 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2143 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2147 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab58 FermatRank60Midwindow.lab1439) : False:=by
  exact c.finish lab58 FermatRank60Midwindow.lab1439 h 180458904744991 36 241855829274258847212524274124505213425368253417857893516406007509681051208062169689922235427882795008 120927914637133647666109674750983150322558323067734711761241936646748762970891835846958345906987236409 [1030621033808155,1190923096886072,1425723605936035,1802676649008009,2506916779274058,4291693413949438,17837732582079692]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2148 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 lab1937) : False:=by
  exact c.finish FermatRank56Midwindow.set350 lab1937 h 180458904744991 37 19586779471238444784229453054452057434922459231800315188220162850988981068869147244483296886784 9793389735619628710286329283320494125990695806978488498080078369626366448997649890241364743529 [891802152949706,1001457813417590,1151082268714286,1367398202991934,1707781809363286,2321888693714548,3761927793528583,11115112422805018]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2146 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatRank60Midwindow.lab1439) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n2147 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2138 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatRank60Midwindow.lab1441) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2139 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2146 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2134 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1229) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:76235434510093∈X
  · exact n2135 c (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2138 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2080 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2081 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2134 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1908 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n1909 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2080 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1700 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1701 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1908 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1522 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1240) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n1523 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1700 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1384 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1303) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n1385 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1522 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1352 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1304) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n1353 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1384 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1302 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set350 FermatRank56Midwindow.set819) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n1303 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1352 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2151 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s378 FermatWindowSuccessorSieve.s838) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s378 FermatWindowSuccessorSieve.s838 h 70368206127103 36 6653182131791455422768864230980953079964046589073277263007104515043068597596268888547737468928 3326591065896062182316945556964986992605714812317316250647041510481355045207004539120774411663 [358049883355545,405403749099558,471418697695794,569832455374055,732252109334973,1051209766644662,1963496096654995]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2151
