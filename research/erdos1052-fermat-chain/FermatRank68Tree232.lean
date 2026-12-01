import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank64Clash00
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets09
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Extra0747
import FermatRank68Sets01
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank68Tree231

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7467 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab397 FermatRank66Midwindow.lab397) : False:=by
  exact _c.completeState row7467 (by simpa only [same7467] using h) (close7467)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7468 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank66Midwindow.lab127) : False:=by
  exact _c.completeState row7468 (by simpa only [same7468] using h) (close7468)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7466 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank66Midwindow.lab397) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n7467 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7468 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7462 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab127 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7463 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7466 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7470 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab231 FermatRank66Midwindow.lab231) : False:=by
  exact _c.finish FermatRank66Midwindow.lab231 FermatRank66Midwindow.lab231 h 3000000000000001 35 14103374113507725397497533796104422344852797721498937722488085002341139398408981871157965707689408697892193669712496520315560525824 7051687056753873380335287843640152883451309231917675206797686823663056739594687052465775875732276305617091831607648060665116455367 [23106028912691593,28778857806051499,38910987147023316,62165354176378169,170871537078921109]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7471 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank66Midwindow.lab74) : False:=by
  exact _c.finish FermatRank66Midwindow.lab74 FermatRank66Midwindow.lab74 h 3000000000000001 36 11562346707034856664793095854904846293767422895468206792051529588441843498691604929705557759416544602084875763187712 5781173353517441829034720554121975953715481503635406669238000993829839695627241078503038526265018839874996424540217 [15420302305260945,17489058426083060,20384696214857852,24726795486587571,31960010104098096,46412888954426982]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7469 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank66Midwindow.lab231) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7470 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7471 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7461 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab74 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n7462 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7469 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7475 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab401 FermatRank66Midwindow.lab401) : False:=by
  exact _c.finish FermatRank66Midwindow.lab401 FermatRank66Midwindow.lab401 h 3000000000000001 34 462139362951421145825199187430749711396136475738077191290489569356714455807065517954104220309566544212531402169139085977700287310200832 231069681475710857481812206084309602976803895836250809417733658379543650856815398301650429562913996223272303717438640085463706254739249 [27607937970703329,36740289011255796,56650885284677995,133892016874868919]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7476 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab303 lab303) : False:=by
  exact _c.finish lab303 lab303 h 3000000000000001 35 231069681475710572912599593715374855698068237869038595645244784678357227903532758977052110154783272106265701084569542988850143655100416 115534840737855487640639235186547162386784703491918487208278181278093094443970852113625205057308244919953781898910183777162706283059131 [20099573540934112,24147776244254159,30707277619731720,43165633888186826,75980923914289102]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7474 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab303 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n7475 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7476 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7477 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab123 lab427) : False:=by
  exact _c.finish FermatRank66Midwindow.lab123 lab427 h 1961551175090173 36 189437488448059091595970082486761001677085456719351100080972260777031163882563255168295858330280666760558604504067473408 94718744224029788387738205920224715930890048249729790753215014363556994666110494657690041260739343025258840504215450181 [14056136945530226,17061866073954226,22055613706640287,31984274403708161,61307801106586313,2550223693159335511]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7473 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab123 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7474 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7477 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7479 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab196 FermatRank66Midwindow.lab196) : False:=by
  exact _c.finish FermatRank66Midwindow.lab196 FermatRank66Midwindow.lab196 h 3000000000000001 36 27545652565444776166987370695516449892290620549802612739234541020197537887517542717105401772830876363070690761157219766241329152 13772826282722426109326541361252294085449005918443757558715449029771760997187752489951275063635198895524626014148224740746547293 [13039076568170338,14417541344158617,16234812334820022,18740079336405526,22415267812630286,28329516797948277,39425351189187550]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7480 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab155) : False:=by
  exact _c.finish FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab155 h 3000000000000001 37 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088767643342824411372327754153000733288775603669337214538296910718895925890963979142030949386827265443 [10333001592711024,11085700275851144,12010596292575053,13174413137406058,14683459425050526,16718097009113382,19610818650837187,24049507653970851]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7478 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank66Midwindow.lab196) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7479 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7480 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7472 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank66Midwindow.lab401) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n7473 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7478 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7460 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab155 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:802455168387583∈X
  · exact n7461 _c _card _cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7472 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7484 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab305 FermatRank64Midwindow.lab795) : False:=by
  exact _c.finish lab305 FermatRank64Midwindow.lab795 h 1961551175090173 35 924278725902842291650398374861499422792272951476154382580979138713428911614131035908208440619133088425062804338278171955400574620401664 462139362951422132405742159363266988472871271157479501005287063356877356084272074010146912110249113147402529120268652042073001327991167 [16394888200992970,20922933560346518,29590825673653557,52856750466444054,324236300324683546]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7485 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab125 lab429) : False:=by
  exact _c.finish FermatRank66Midwindow.lab125 lab429 h 1961551175090173 36 757749953792236366383880329947044006708341826877404400323889043108124655530253020673183433321122667042234418016269893632 378874976896119302631161353033736670032869908213427806787148959860019339714550560697664316377652762854148280493644966017 [12184224842314084,14315867946911314,17570705999347622,23154022654633742,34955956516344190,76422995517866289]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7483 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab125 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7484 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7485 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7487 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab228 FermatRank66Midwindow.lab228) : False:=by
  exact _c.finish FermatRank66Midwindow.lab228 FermatRank66Midwindow.lab228 h 3000000000000001 36 110182610261779104667949482782065799569162482199210450956938164080790151550070170868421607091323505452282763044628879064965316608 55091305130889726114703085007499609374535016964655525599682392043455805367339763090382404442907912349000987084513743524267087801 [11412582992462079,12406597581080337,13666988362138630,15317397457235412,17571993595002495,20836885689741297,25987233644240330]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7488 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab72) : False:=by
  exact _c.finish FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab72 h 3000000000000001 37 90330833648709817693696061366444111670057991370845365562902574909701902333528163513324669995441754703788091899904 45165416824355088345117042511978460190586020947421771642206884673797185844991471150132231250975650969091516577351 [9309952857489746,9887643253816193,10581771512598814,11431486393849274,12495701960092895,13867373244454405,15702233846395042,18282559981969742]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7486 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank66Midwindow.lab228) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7487 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7488 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7482 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab72 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n7483 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7486 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7491 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab301 FermatRank66Midwindow.lab399) : False:=by
  exact _c.finish lab301 FermatRank66Midwindow.lab399 h 1961551175090173 36 1805231886528988850879684325901366060141158108351864028478474880299665842996349679508219610584244313330200789723199554600391747305472 902615943264497477172872525672169062578375351231121639941830124736776443501875927301346870566860377781478337465313368314762518295493 [10647777388856236,12190081667066061,14398323369576457,17822564032900085,23848831458585882,37260322901816637,93114613740278538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7492 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab129 lab425) : False:=by
  exact _c.finish lab129 lab425 h 1961551175090173 37 1479980378500461653093516269427820325602230130619930469382595787320555967832525431002311393205317709066864097688027136 739990189250233935109158127340672672284158152351525561051804259848419704129758979438059235072161634282842031112323643 [8807813220131465,9753414510035518,11002087552942737,12727342904629947,15266375886425687,19372657569762458,27145074033701662,47452483971451832]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7490 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab129 FermatRank66Midwindow.lab399) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7491 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7492 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7494 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab156 lab156) : False:=by
  exact _c.finish lab156 lab156 h 3000000000000001 37 215200410667537313804588833558722264783520473045332912025269851720293264746230802477385951350241221586489771571540779423760384 107600205333769130406523074558950506620028015243073009617558947730153192154351227028296678875722108486187575998839410228486179 [8407966299762098,8851178084914020,9373522357249138,9998269349743120,10758804846697792,11704796875071970,12913500045411062,14511996463149223]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7495 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 FermatRank62Midwindow.lab21) : False:=by
  exact _c.finish FermatRank62Midwindow.lab21 FermatRank62Midwindow.lab21 h 3000000000000001 38 176427409470136362683000119856336155605582014396182354615044091620511527995172194361962246084847177155836116992 88213704735068641853817550446254141746616230516929640892001445735403556144611834822871671998569175441190705629 [7279112094545936,7570977512953263,7905571876610891,8293019527729105,8746917623706725,9285964846209795,9936601599827585,10737479183509836,11747429046961174]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7493 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 lab156) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7494 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7495 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7489 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 FermatRank66Midwindow.lab399) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n7490 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7493 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n7489
