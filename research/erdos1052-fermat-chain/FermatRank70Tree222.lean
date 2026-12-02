import BinaryChildSieveSets12
import BinaryChildSieveSets21
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Sets00
import FermatRank62Sets03
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets16
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank68Sets00
import FermatRank68Sets02
import FermatRank70Links0417
import FermatRank70Links0418
import FermatRank70Tree221

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7146 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab304 FermatRank62Midwindow.lab1067) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7148 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab500 FermatRank62Midwindow.lab1319) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab596 FermatRank62Midwindow.lab1177) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab721 FermatRank62Midwindow.lab721) : False:=by
  exact _c.completeState row7152 (by simpa only [same7152] using h) (close7152)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7153 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatWindowSuccessorSieve.s516) : False:=by
  exact _c.completeState row7153 (by simpa only [same7153] using h) (close7153)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7151 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatRank62Midwindow.lab721) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7152 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7153 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7149 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatRank62Midwindow.lab1177) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n7150 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7151 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7147 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatRank62Midwindow.lab1319) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7148 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7149 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7145 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatRank62Midwindow.lab1321) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7146 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7147 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7143 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatRank62Midwindow.lab1326) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n7144 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7145 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7141 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s516 FermatWindowSuccessorSieve.s855) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n7142 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7143 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1070 FermatRank62Midwindow.lab1070) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7159 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab167 FermatRank64Midwindow.lab167) : False:=by
  exact _c.completeState row7159 (by simpa only [same7159] using h) (close7159)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7157 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab167 FermatRank62Midwindow.lab1070) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7158 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7159 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7161 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab394 FermatRank64Midwindow.lab394) : False:=by
  exact _c.completeState row7161 (by simpa only [same7161] using h) (close7161)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7162 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab70 FermatRank64Midwindow.lab70) : False:=by
  exact _c.completeState row7162 (by simpa only [same7162] using h) (close7162)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7160 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab70 FermatRank64Midwindow.lab394) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7161 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7162 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab70 FermatRank62Midwindow.lab1070) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7157 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7160 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7165 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab472 FermatRank64Midwindow.lab472) : False:=by
  exact _c.finish FermatRank64Midwindow.lab472 FermatRank64Midwindow.lab472 h 3000000000000001 38 3063723831867512925221467660607804525260022564642861857578846444946170690368053596405262007843247488073757571561346455238391675347558182344043540774912 1531861915933761406195120533193021070177589556373034148924677146449037620650098844209032929126800892585851548796233824010576479099126881665696895521879 [11775009436888857,12785778118392073,14059715694239294,15714984884334610,17952939316027396,21146973824221342,26076179525014377,34681810566885138,53522974244588846]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7166 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab157 FermatRank64Midwindow.lab157) : False:=by
  exact _c.finish FermatRank64Midwindow.lab157 FermatRank64Midwindow.lab157 h 3000000000000001 39 2511727822970378501120680602004232560058492189109613501238968016611250547784477758315552223408849330083359962520829875828615895744249856 1255863911485194333044151556851679096352473337883508738733235348827339659935192999385412930287129969245825798636334861802071359991676329 [9636763119530774,10232469023354826,10945659503530244,11814891992846381,12897668723900632,14283701526448260,16121136843738945,18673387617311000,22458310210401742,28653239310893277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7164 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab157 FermatRank64Midwindow.lab472) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7165 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7166 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7168 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab350 FermatRank64Midwindow.lab350) : False:=by
  exact _c.finish FermatRank64Midwindow.lab350 FermatRank64Midwindow.lab350 h 3000000000000001 39 23935342436464944728292716098498472853593926286272358262334737851141958518500418721916109436275371000576231027823019181549934963652798299562840162304 11967671218232530608772996125866389945482472488369097344898365437626970321666094400806168589445844933213224286157674247379322122823232972473641098537 [8013428953907044,8382050118441191,8809180297386397,9309950491505824,9905201248520749,10624456233295302,11510970263352848,12630762377960074,14089860176911908,16070018615669023]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7169 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab43 FermatRank62Midwindow.lab43) : False:=by
  exact _c.finish FermatRank62Midwindow.lab43 FermatRank62Midwindow.lab43 h 3000000000000001 40 19622873616956082040005317203158066875456970227418855478429437629775394904566232486840251745381635391276249707193983404911061685501952 9811436808478096814296616341321142624641048257354216184081819586339090085120517300296059176324719543596948949082502796889196489756887 [7034007324053295,7285191210376254,7569732902468842,7894750009450386,8269540116519689,8706484591057175,9222442700491095,9840977213930710,10596053915980766,11538495109075584,12747917696920634]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7167 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab43 FermatRank64Midwindow.lab350) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7168 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7169 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7163 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab43 FermatRank64Midwindow.lab472) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7164 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7167 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7155 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab43 FermatRank62Midwindow.lab1070) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7156 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7163 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7172 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab20 FermatRank64Midwindow.lab475) : False:=by
  exact _c.finish FermatRank68Midwindow.lab20 FermatRank64Midwindow.lab475 h 1219767446077951 39 9581481258279336933596346290604524841531723743856863026576873842663767043245230706464966672549626655896606302340812209429229338624 4790740629139710980297782598320451863281479337247720218753720948806754474306667397140635847204801190234882870115200934524382113239 [4394813088850123,4717994815658723,5114424377301475,5612186396490027,6255826951319374,7120485192501791,8343600377391026,10206364072741069,13388208901255101,20058277469488624]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7173 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab19 FermatRank68Midwindow.lab176) : False:=by
  exact _c.finish FermatRank64Midwindow.lab19 FermatRank68Midwindow.lab176 h 1219767446077951 40 74855322330307319793721455395347850324466591748881742395131826895810680025353364894257552129293958249192236737037595386165854208 37427661165154053402095951327725755555143640811349660536294723779439848350504702741472061308112343315456550613790110567444808617 [3804540099079882,4023137812209851,4282125573751235,4593837057351718,4976196691428225,5456292329920566,6077089038424160,6911059157427710,8090764002317866,9887415195466823,12956331194761072]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7171 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab19 FermatRank64Midwindow.lab475) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7172 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7173 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7176 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab27 FermatRank64Midwindow.lab483) : False:=by
  exact _c.finish FermatRank68Midwindow.lab27 FermatRank64Midwindow.lab483 h 1219767446077951 39 40187645167526056017930889632067720960935875025753816019823488265780008764551644133048835574541589281333759400333278013257854331907997696 20093822583763231930942889764426541108056362390018592801955756154238982124029654283085398134313780124014991660792221361934663038192419799 [3842935864911009,4073467086484149,4348421795396587,4682009749520549,5095224379653302,5620439521982388,6310329910410145,7256742394789414,8635425233727192,10830186723633849]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7177 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab62 FermatRank68Midwindow.lab194) : False:=by
  exact _c.finish FermatRank64Midwindow.lab62 FermatRank68Midwindow.lab194 h 1219767446077951 40 313965977871297312640085075250529070007311523638701687654871002076406318473059719789444027926106166260419995315103734478576986968031232 156982988935650506858718243140831259794257359710454606861480799576606252444846399879455602934798594433734162291700847721589088127184297 [3393238757915739,3555695142990158,3744399047861881,3966270584208103,4230896882007318,4551953923144774,4949646540234388,5455132477217889,6119107791912464,7029969194951695,8356863129412609]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7175 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab62 FermatRank64Midwindow.lab483) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n7176 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7177 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n7175
