import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Case526
import FermatRank60Context
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree012
import FermatRank60Tree013

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n492 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab36) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n493 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n494 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n495 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63) : False:=by
  exact c.finish FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63 h 1219767446077951 36 12994694631433982075512500259453020155477634707334499716332453745674419006129106108807118848 6497347315717035150973471448736295585299288409915545097838208631959049330507152509039278939 [5302367818522472,5863048046426740,6602245847167016,7621362602840345,9116533853233505,11522974537602890,16038928230774048]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n491 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n492 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n495 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n483 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n484 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n491 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n477 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n478 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n483 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n498 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48) : False:=by
  exact c.finish FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48 h 1219767446077951 35 6497347315716991037756250129726510077738817353667249858166226872837209503064553054403559424 3248673657858513273506770510773606331767433164626940266697369170047490288288023280052083137 [6404165375444960,7319124054817570,8626241674013658,10646410739158439,14181935109442792,21961112591024956]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n499 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51) : False:=by
  exact c.finish FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51 h 1219767446077951 36 793133217250609257538604752163880624723976727742584211201931991313135925667059699023872 396566608625308772848774515631292613984503464416410290474106467808116933128748206898627 [3445010648683420,3634450414582125,3859146457444199,4129950822768584,4462678509277965,4881310844927677,5424047810012137]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n497 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n498 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n499 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n502 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab458 FermatRank58Midwindow.lab57) : False:=by
  exact c.finish lab458 FermatRank58Midwindow.lab57 h 1219767446077951 35 1703240614731314898601574434007026257818764536359747546819127377353037447971354195893566681645056 851620307365664182386759323197223823734201164813393536934115306275159227532764648855295894957879 [4426901851733571,4797937642673127,5266055782896172,5875094132320798,6699960665572777,7880087282732886]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n503 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab24 lab1240) : False:=by
  exact c.finish FermatRank58Midwindow.lab24 lab1240 h 1219767446077951 36 3172532869002437030154419008655522498895906910970336844807727965252543702668238796095488 1586266434501236691988343857542016633738552195963366395069753829000522908224304058150711 [3141655434190826,3289752414715049,3462579158268355,3666894138166229,3912165387798931,4212079630551380,4587186488446457]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n501 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n502 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n503 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n506 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab474 lab723) : False:=by
  exact c.finish lab474 lab723 h 1219767446077951 35 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369202734231332017725628080089998000241381926475503852067966356483146237963304661 [4107085432695162,4414420685707875,4794977326223771,5278461035189515,5913158974583727,6783161812396555]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n507 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab27 lab1254) : False:=by
  exact c.finish FermatRank58Midwindow.lab27 lab1254 h 1219767446077951 36 49570826078163078596162797010242539045248545483911513200120749457070995354191231188992 24785413039081827218206151046638282653022554539186296124160806367398073930348737107749 [3099036130849931,3241735265567070,3407886433113390,3603788611297648,3838218386726171,4123780968015819,4479253442340578]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n505 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab65) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n506 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n507 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n510 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab476 lab727) : False:=by
  exact c.finish lab476 lab727 h 1219767446077951 35 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929511235106401003037957435241680500981662792779094462507326335015661277517885589414101 [3572795080125174,3787700151088993,4045805916272476,4361594432377485,4756835105620348,5265828031281318]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n511 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab405 lab1256) : False:=by
  exact c.finish lab405 lab1256 h 1219767446077951 36 207915114102943713208200004151248322487642155317351995461319259930790704098065697740913901568 103957557051473196711461196727132706616095749762836682662904628375438639982077059241096124709 [2792665843217794,2899491973836409,3021885989399775,3163518432424001,3329312172448444,3526026300787243,3763200309188514]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n509 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab405 lab1271) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n510 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n511 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n513 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab468 lab875) : False:=by
  exact c.finish lab468 lab875 h 828652498124287 36 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197141391761749133240390213392946653507460544157821942516978356003832549073109 [2696836841762957,2882510428533597,3109164057403283,3392047706568469,3755049538464144,4237821163674058,4911349064919373]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n514 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 lab1287) : False:=by
  exact c.finish FermatRank56Midwindow.set359 lab1287 h 828652498124287 37 387272078735649051532521851642519836291004261593058696875943355133367151204618993664 193636039367827709845454605914417110603931693584549407974896098455357162413906598181 [2250111577259171,2362692994261945,2494641500827094,2651424909116605,2840783119945768,3074045114646579,3368482125132422,3751791637766037]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n512 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 lab1289) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n513 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n514 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n508 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank58Midwindow.lab79) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n509 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n512 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n504 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank58Midwindow.lab81) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n505 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n508 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n500 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank56Midwindow.set711) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n501 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n504 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n496 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank56Midwindow.set714) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n497 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n476 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank56Midwindow.set718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n477 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n496 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank56Midwindow.set722) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n441 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n476 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set359 FermatRank56Midwindow.set724) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n403 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n440 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n519 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set383 FermatRank56Midwindow.set702) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n522 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab277 lab1193) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n525 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1203 lab1203) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n526 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab613 lab613) : False:=by
  exact c.completeState row526 (by simpa only [row526_eq] using h) (close526)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n524 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab613 lab1203) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n525 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n526 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n524
