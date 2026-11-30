import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets17
import FermatMiddle16Sets00
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank62Sets09
import FermatRank62Sets22
import FermatRank64Extra092
import FermatRank64NineGate
import FermatRank64Tree016

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n593 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank60Midwindow.lab683) : False:=by
  exact c.completeState row593 (by simpa only [same593] using h) (close593)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n591 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank62Midwindow.lab1779) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n592 c card cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n593 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n589 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n590 c card cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n591 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n595 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1767 FermatRank62Midwindow.lab1767) : False:=by
  exact c.finish FermatRank62Midwindow.lab1767 FermatRank62Midwindow.lab1767 h 3000000000000001 38 223247153854062906389505564214168945664821105309744830456676663604417324380501337164161572096580780032 111623576927031755723036948569737868431523204665871161918507327346780544837396978997071654477101733911 [14020824317019109,15566356579333609,17616078044485184,20464792350804643,24692774499879535,31621684256205306,45054282747862885,82245349001843267,688267932770158296]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n597 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1777 FermatRank62Midwindow.lab1777) : False:=by
  exact c.finish FermatRank62Midwindow.lab1777 FermatRank62Midwindow.lab1777 h 3000000000000001 38 13952947115878931649344097763385559104051319081859051903542291475276082773781333572760098256036298752 6976473557939485405269707273773935728338430213036664360959029514585946973819867138188916212937458931 [13539218762716276,14959601788401744,16822472868008957,19372752329462829,23077008678455065,28947507195452412,39669690249524261,65493713944553545,214294079656117907]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n598 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set396) : False:=by
  exact c.finish FermatRank56Midwindow.set396 FermatRank56Midwindow.set396 h 3000000000000001 39 6976473557939465824672048881692779552025659540929525951771145737638041386890666786380049128018149376 3488236778969744202709028506713845457900838502511335282013323760725674511298228451053223211175770971 [12049312660514326,13088257715314971,14396705214953426,16095146306082792,18388477803001450,21655602953611930,26683935298808251,35423080601389184,54382866092143002,126743169494954241]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n596 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank62Midwindow.lab1777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n597 c card cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n598 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n594 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank60Midwindow.lab1249) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n595 c card cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n596 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n588 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n589 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n594 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n584 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n585 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n588 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n601 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab36 FermatRank58Midwindow.lab36) : False:=by
  exact c.finish FermatRank58Midwindow.lab36 FermatRank58Midwindow.lab36 h 3000000000000001 38 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698029229625155145563223467046680866763888276845829375929499498995312177015369500020611708938964200021 [13217692995098433,14557752903836283,16302371221676546,18667319985058105,22054992827123893,27311828056550196,36574171475555185,57237703397395034,144045371666379859]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n602 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab30) : False:=by
  exact c.finish FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab30 h 3000000000000001 39 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120584059731785543588831810927332978084981408719385506652072660222706469146373093190571 [10555481442326659,11304714425226678,12218898795373748,13359246392351020,14821531081758915,16764491440967525,19471751629267497,23504706751439061,30152822754837580,43180205808595297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n600 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab36) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n601 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n602 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n604 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l3 FermatRank58Midwindow.lab63) : False:=by
  exact c.finish FermatMiddleCardQuota.l3 FermatRank58Midwindow.lab63 h 1899534375366751 39 15850505483147102069767203353297698172258359224246152767384700514161967053022770414968433543237154736439296 7925252741573598345402594289832524266482031146549750350529258520141429779530559155045696230337740626573989 [6533110680304082,6981256291097417,7525370275589701,8199975934376672,9058411781894844,10187671345289730,11739918631852212,14007578952744117,17633345913910512,24358795920480040]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n605 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatMiddleCardQuota.l22) : False:=by
  exact c.finish FermatRank56Midwindow.set380 FermatMiddleCardQuota.l22 h 1899534375366751 40 12994694631433982075512500259453020155477634707334499716332453745674419006129106108807118848 6497347315717035150973471448736295585299288409915545097838208631959049330507152509039278939 [5891519798358303,6227072797886240,6624213598008910,7101611323905871,7686328797206551,8419137197980655,9364454359169522,10630395395601169,12413391489431027,15111510460371186,19672497876501421]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n603 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n604 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n605 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n599 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n600 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n603 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n583 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n584 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n599 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n577 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n578 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n583 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n610 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab48 FermatRank58Midwindow.lab48) : False:=by
  exact c.finish FermatRank58Midwindow.lab48 FermatRank58Midwindow.lab48 h 3000000000000001 37 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294331649777480552219392085892552339401195333752597648197319367642115986547465691403568725625399 [9198770055466064,9758891582465377,10430293719853561,11249796592087030,12272477865537255,13584590520930077,15329256099459642,17762583176981378]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n611 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab785 FermatRank62Midwindow.lab785) : False:=by
  exact c.finish FermatRank62Midwindow.lab785 FermatRank62Midwindow.lab785 h 3000000000000001 38 7925252741573551034883601676648849086129179612123076383692350257080983526511385207484216771618577368219648 3962626370786793925286181897817563547594704004360303654519843468197293551829257784160011897701498034612287 [8180197473031402,8580642732489294,9048186200664750,9601234323975381,10265603481404480,11078666053610867,12096631083818106,13408123003009889,15161485264589550]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n609 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab785 FermatRank58Midwindow.lab48) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact n610 c card cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n611 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n613 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1765 FermatRank62Midwindow.lab1765) : False:=by
  exact c.finish FermatRank62Midwindow.lab1765 FermatRank62Midwindow.lab1765 h 3000000000000001 38 51978778525735928302050001037812080621910538829337998865329814982697676024516424435228475392 25989389262868089994383773764910907892145846101143229300712442346143318678401504209555195849 [7847826072160973,8206225664318820,8621848720645667,9109589019451484,9689999974789303,10392265163494143,11259259223094466,12356643311680312,13790322522776423]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n614 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab26) : False:=by
  exact c.finish FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab26 h 3000000000000001 39 6497347315716991037756250129726510077738817353667249858166226872837209503064553054403559424 3248673657858513273506770510773606331767433164626940266697369170047490288288023280052083137 [7136069989781527,7404723085724576,7710700570499237,8062361408330663,8470761965205033,8950839538787914,9523278984439535,10217571365262758,11077258502618830,12169432406843513]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n612 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank62Midwindow.lab1765) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact n613 c card cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n614 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n608 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n609 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n612 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n615 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51) : False:=by
  exact c.finish FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51 h 1219767446077951 40 793133217250609257538604752163880624723976727742584211201931991313135925667059699023872 396566608625308772848774515631292613984503464416410290474106467808116933128748206898627 [3827789609648245,4049816176248653,4313163687731751,4630550922498109,5020513322937710,5511157405563507,6147254184680422,7004739012545925,8223540737133178,10092987398416446,13323793034844775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n607 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n608 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n615 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n618 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57) : False:=by
  exact c.finish FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57 h 1219767446077951 39 1703240614731314898601574434007026257818764536359747546819127377353037447971354195893566681645056 851620307365664182386759323197223823734201164813393536934115306275159227532764648855295894957879 [4932833491931694,5362400894752318,5904365574762375,6609480898860898,7564471719195071,8930765587097271,11047001216133394,14764181738901721,23004213529777488,56845009929807415]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n619 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240) : False:=by
  exact c.finish FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240 h 1219767446077951 40 3172532869002437030154419008655522498895906910970336844807727965252543702668238796095488 1586266434501236691988343857542016633738552195963366395069753829000522908224304058150711 [3490728260212029,3665724119253912,3869941412182279,4111366154913651,4401186061273798,4755573776428978,5198811353572651,5769101595002895,6530212876221597,7597161697959204,9200639657461281]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n617 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab57) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n618 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n619 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n622 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723) : False:=by
  exact c.finish FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723 h 1219767446077951 39 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369202734231332017725628080089998000241381926475503852067966356483146237963304661 [4576466625003180,4933764295791154,5376186699099380,5938268664588205,6676147229368725,7687583387382762,9159319242302185,11498137445464147,15790296401779460,26237476747660461]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n622
