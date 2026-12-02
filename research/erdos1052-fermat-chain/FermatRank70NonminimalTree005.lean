import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets17
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank70NonminimalExtra003
import FermatRank70NonminimalTree004
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab516 FermatRank60Midwindow.lab774) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n207 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n208 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n213 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1161 FermatRank62Midwindow.lab1161) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n214 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab578 FermatRank62Midwindow.lab578) : False:=by
  exact _c.completeState row214 (by simpa only [same214] using h) (close214)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n212 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab578 FermatRank62Midwindow.lab1161) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n213 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n214 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n216 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1050 FermatRank62Midwindow.lab1050) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1050 FermatRank62Midwindow.lab1050 h 3000000000000001 41 604185331006966104292610573417408187907834657844786082957722010817418798658802653269613667282585441772993309436654125056 302092665503483363989265959375957768297830937362308945207563010922990117332753818042866922268488534040460769696139142799 [39718065974379461,57229313568285848,106671283494303938]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n217 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab494 FermatRank62Midwindow.lab494) : False:=by
  exact _c.finish FermatRank62Midwindow.lab494 FermatRank62Midwindow.lab494 h 3000000000000001 42 495328296348346939680225104790553067883073725757692273980771891067561470406961575467763548226161085513728 247664148174173928539933281243137414483553230331006462481070941916356207082634287113585171835859485883249 [22676909284131151,26995513032206871,33742814176503785,45769047772197794]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n215 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab494 FermatRank62Midwindow.lab1050) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n216 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n217 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n211 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab494 FermatRank62Midwindow.lab1161) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n212 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n215 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n205 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab494 FermatRank60Midwindow.lab774) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n206 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n211 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n221 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1164 FermatRank62Midwindow.lab1164) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n222 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab584 FermatRank62Midwindow.lab584) : False:=by
  exact _c.finish FermatRank62Midwindow.lab584 FermatRank62Midwindow.lab584 h 3000000000000001 41 97860323430708949706251643746312443416803530482689880355111376047613361458812251540116850084870290907967810174976 48930161715354513116460321405415360420121161101695397534445933130611424033489960068898939902148399587390377415183 [52429738719035544,89153257081412294,338153402647892492]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n220 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab584 FermatRank62Midwindow.lab1164) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n221 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n222 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n224 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1085 FermatRank62Midwindow.lab1085) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1085 FermatRank62Midwindow.lab1085 h 3000000000000001 41 9666965296111457668681769174678531006525354525516577327323552173078700778540842452313818676521367068367892950986466000896 4833482648055734484467216288233226095182964925438383593424614798666603270791481179253007269307863794958375770722432003753 [35074045594061590,47868521868477157,77644562453022099]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n225 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab511 FermatRank62Midwindow.lab511) : False:=by
  exact _c.finish FermatRank62Midwindow.lab511 FermatRank62Midwindow.lab511 h 3000000000000001 42 7925252741573551034883601676648849086129179612123076383692350257080983526511385207484216771618577368219648 3962626370786783398249518241001062016192462919865599459815532292189508649243797567733910489283083997314903 [21118432721753589,24766670561705596,30254502055450967,39442387880836984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n223 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab511 FermatRank62Midwindow.lab1085) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n224 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n225 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n219 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab511 FermatRank62Midwindow.lab1164) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n220 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n223 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n228 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1146 FermatRank62Midwindow.lab1146) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1146 FermatRank62Midwindow.lab1146 h 3000000000000001 41 932553412370611105348497201353461946545675808202191026398331388754566924123076648492462729700330520936755670189071838828560384 466276706185306299569026071739131446215110699309457571671969838013376465853931116354860477869634072471814412138400874744608399 [25595767342660577,31533455963094950,41704063246135359]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n229 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab574 FermatRank62Midwindow.lab574) : False:=by
  exact _c.finish FermatRank62Midwindow.lab574 FermatRank62Midwindow.lab574 h 3000000000000001 42 764533776802413669580090966768065964193777581896014690274307625371979386396970715157162891288049147718498516992 382266888401207760508853197906796596525234694461356367436627463342978837343788705281674491011315499744031828849 [17343505586203777,19632983731087523,22792164587603112,27432801537410651]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n227 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab574 FermatRank62Midwindow.lab1146) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n228 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n229 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n230 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank62Midwindow.lab1004) : False:=by
  exact _c.finish FermatRank60Midwindow.lab482 FermatRank62Midwindow.lab1004 h 1219767446077951 43 61916037043543367460028138098819133485384215719711534247596486383445183800870196933470443528270135689216 30958018521771796059350265307650880808704204131711614777426541655007908015587354854516186166058686100009 [11850820466973703,14954003871462420,20615612895041596,34218581067367067,111707157120095142]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank62Midwindow.lab1146) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n227 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n230 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n218 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank62Midwindow.lab1164) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n219 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n226 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n204 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab482 FermatRank60Midwindow.lab774) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n205 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n218 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n235 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab687 FermatRank62Midwindow.lab1417) : False:=by
  exact _c.finish FermatRank62Midwindow.lab687 FermatRank62Midwindow.lab1417 h 1321362529737914 40 195720646861417899412503287492624886833607060965379760710222752095226722917624503080233700169740581815935620349952 97860323430709023766413959775581993852728267302018055903183636035966614478501990859887317128564180861105025554663 [52854501189516592]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n236 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab586 FermatRank62Midwindow.lab1855) : False:=by
  exact _c.finish FermatRank62Midwindow.lab586 FermatRank62Midwindow.lab1855 h 1219767446077951 41 1529067553604827339160181933536131928387555163792029380548615250743958772793941430314325782576098295436997033984 764533776802415027679817310864551330608889475071099696938025861654135131773761824203515070070059527993470020593 [23080694473946923,41817035793338280,285255477672343310]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n234 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab586 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n235 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n236 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n238 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab683 FermatRank62Midwindow.lab1413) : False:=by
  exact _c.finish FermatRank62Midwindow.lab683 FermatRank62Midwindow.lab1413 h 1219767446077951 41 15850505483147102069767203353297698172258359224246152767384700514161967053022770414968433543237154736439296 7925252741573566596748124503098184359766134283231800412938101734782178776277516906806777242425565818377583 [20880233337585907,34972641390575806]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n239 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab514 FermatRank62Midwindow.lab1851) : False:=by
  exact _c.finish FermatRank62Midwindow.lab514 FermatRank62Midwindow.lab1851 h 1219767446077951 42 123832074087086734920056276197638266970768431439423068495192972766890367601740393866940887056540271378432 61916037043543552165557919544730703513748383012182165907529679621353766817673885593897896282759459884713 [14079023832723673,18952237450444210,29772880014161528,74473507718462210]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n237 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab514 FermatRank62Midwindow.lab1875) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n238 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n239 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n233 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab514 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n234 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n237 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n241 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab576 FermatRank62Midwindow.lab1877) : False:=by
  exact _c.finish FermatRank62Midwindow.lab576 FermatRank62Midwindow.lab1877 h 980794302729343 42 11945840262537713587188921355751030690527774717125229535536056646437177912452667424330670176375767933101539328 5972920131268877197287743630623250326521799346585369158205126304696721261649135042258370198396327819077736079 [12294962585175114,17108629941126150,29051407399748435,109155690528937889]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n242 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1872) : False:=by
  exact _c.finish FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1872 h 980794302729343 43 967438078805365116562939657794048960709128370620492722618695099741330996888596827085475680129220870144 483719039402684794426638497222592354451275385033139622545007540471512530256192148234310029052280340439 [9301685322470482,11656187755253336,15868994126904044,25574256477228427,71626520026720523]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n242
