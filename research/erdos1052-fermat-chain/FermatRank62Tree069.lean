import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets06
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank62Extra060
import FermatRank62Sets08
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets18
import FermatRank62Sets19
import FermatRank62Sets21
import FermatRank62Tree068

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2269 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab540 FermatRank60Midwindow.lab540) : False:=by
  exact c.completeState row2269 (by simpa only [same2269] using h) (close2269)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2267 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab540 lab1569) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2268 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2269 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2263 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab540 lab1758) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2264 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2267 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2257 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab540 FermatRank60Midwindow.lab1173) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2258 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2263 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2273 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1169 FermatRank60Midwindow.lab1169) : False:=by
  exact c.completeState row2273 (by simpa only [same2273] using h) (close2273)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2274 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1467 lab1467) : False:=by
  exact c.completeState row2274 (by simpa only [same2274] using h) (close2274)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2272 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1467 FermatRank60Midwindow.lab1169) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2273 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2274 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2276 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1576 lab1576) : False:=by
  exact c.completeState row2276 (by simpa only [same2276] using h) (close2276)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2277 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1092 lab1092) : False:=by
  exact c.finish lab1092 lab1092 h 3000000000000001 34 1115397184780907742417801920499451643820049112343957939578551459558407036247000412584143852532755188207961425427927400448 557698592390454685574738410523272241979747883579419440090941575796927598438608001592766390405686389573020154742390992251 [23284071199061433,29284073551827233,40324660435593986,67358249628131344,236420773879096901]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2275 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1092 lab1576) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2276 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2277 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2271 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1092 FermatRank60Midwindow.lab1169) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2272 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2275 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2280 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1755 lab1755) : False:=by
  exact c.finish lab1755 lab1755 h 3000000000000001 33 59928365965859719971016811159158743826576919669492723522106238986824491777740456483748482869221845323600625664 29964182982929885100555551070681020351828462647567140431294293185359803068643820668727209313079041691804936733 [39371538214062579,63386972518573152,180755633545045627]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2281 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1442 lab1442) : False:=by
  exact c.finish lab1442 lab1442 h 3000000000000001 34 29964182982929859985508405579579371913288459834746361761053119493412245888870228241874241434610922661800312832 14982091491464952928050150246007673869389321937327152061144974871346333713244297799711458057830616461561043167 [22209920982785731,27557087351942728,37029290768402598,58397195596491817,151887908921954467]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2279 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1442 lab1755) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2280 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2281 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2283 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1541 lab1541) : False:=by
  exact c.finish lab1541 lab1541 h 3000000000000001 34 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133358995053807020798732985090323175035892713919997403699564841125669539836166509033947701520399 [21419000463411861,26314901255536796,34755824290930978,52777127320826064,118090557498487710]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2284 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab497 FermatRank60Midwindow.lab497) : False:=by
  exact c.finish FermatRank60Midwindow.lab497 FermatRank60Midwindow.lab497 h 3000000000000001 35 914434295133357543503064135118999387002211298667796684602451156415168636745307258357978559405850911309824 457217147566679814231382719099163208560698882849923510316332207019943034755492582715263732403667433479301 [15350512678813240,17465267677765263,20453859054143761,24998942603066099,32744606169563105,48908726139170094]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2282 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab497 lab1541) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2283 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2284 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2278 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab497 lab1755) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2279 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2282 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2270 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab497 FermatRank60Midwindow.lab1169) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2271 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2278 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2256 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab497 FermatRank60Midwindow.lab1173) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n2257 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2270 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2289 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab955 FermatRank60Midwindow.lab955) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2290 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1420 lab1420) : False:=by
  exact c.completeState row2290 (by simpa only [same2290] using h) (close2290)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2288 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1420 FermatRank60Midwindow.lab955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2289 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2290 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2292 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1455 lab1455) : False:=by
  exact c.finish lab1455 lab1455 h 3000000000000001 33 15341661687260088312580303656744638419603691435390137221659197180627069895101556859839611614520792402841760169984 7670830843630049447967664697561995034844284520904194105197835239145412744225760090830517420151706805586771900823 [47836894297539781,89758856299120015,1337507039717911536]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2293 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab690 lab690) : False:=by
  exact c.finish lab690 lab690 h 3000000000000001 34 468190359108279062273568837180927686145132184917911902516454992084566342013597316279285022415795666590629888 234095179554139868011650684466406839142214824815726694857177905764628069016259408160782925478790292761458669 [23626684273201279,29844874130381101,41430159810833022,70606856260729045,283775120521442400]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2291 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab690 lab1455) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2292 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2293 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2287 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab690 FermatRank60Midwindow.lab955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2288 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2291 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2296 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1470 lab1470) : False:=by
  exact c.completeState row2296 (by simpa only [same2296] using h) (close2296)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2297 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1171 lab1171) : False:=by
  exact c.finish lab1171 lab1171 h 3000000000000001 34 4461588739123630969671207681997806575280196449375831758314205838233628144988001650336575410131020752831845701711709601792 2230794369561819140670831023052033097297075130559529627652790281829097756814344164511964801401850804695773244441705990309 [20746834540342598,25278235104744392,32917152397305563,48528170323412274,98209031669465961]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2295 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1171 lab1470) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2296 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2297 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2299 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1445 lab1445) : False:=by
  exact c.finish lab1445 lab1445 h 3000000000000001 34 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965859822414117363882314986641305034374005424197483315144218282016015078641157513424088964480693404353 [19889718603260989,23980944995288235,30687812841725019,43697305487017833,79767597545729374]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2300 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab529 FermatRank60Midwindow.lab529) : False:=by
  exact c.finish FermatRank60Midwindow.lab529 FermatRank60Midwindow.lab529 h 3000000000000001 35 3657737180533430174012256540475997548008845194671186738409804625660674546981229033431914237623403645239296 1828868590266719583522111775392389806649638157945546354253806670266439684159602440063841178785184861351259 [14235555015071328,15997746824523436,18415528397800530,21938354760405195,27548226698411440,37880416034455292]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2300
