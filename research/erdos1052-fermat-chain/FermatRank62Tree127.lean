import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets20
import BinaryChildSieveSets21
import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets11
import FermatOrdinaryCountContext
import FermatRank62Tree124
import FermatRank62Tree126

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4028 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s266 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n4029 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4030 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4100 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s317 FermatWindowSuccessorSieve.s823) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s317 FermatWindowSuccessorSieve.s823 h 70368206127103 35 117049375781552447907344363717370825831960784923420686169513362183556458879642972248060236030822756200218624 58524687890782326247375708033281960330684397297483159558887323827119334840628954593740493466826825265273777 [335671171479954,377535540391352,435087667928723,519178622387022,653665658759102,903236485325857]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4101 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s225 FermatWindowSuccessorSieve.s804) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s225 FermatWindowSuccessorSieve.s804 h 25895446249471 36 223253966868500610174835898813954974807664460989800808276201938979256551512990898605461570798535835648 111626983434279187009155072309930678825207314154968872338247624316022106323086277068891098221506278441 [139137950729533,159004761311603,187325381364373,230954093957121,306899356781646,472187532437525,1109670453965413]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4099 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s225 FermatWindowSuccessorSieve.s826) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n4100 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4101 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4027 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s225 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4028 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4099 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4104 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s320 FermatWindowSuccessorSieve.s868) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s320 FermatWindowSuccessorSieve.s868 h 70368206127103 35 4357086735903403205563752917276177548231754224043248384366007268731553669841269614668311814274738834475586887494926336 2178543367951966860860524663896446432056375325441722007737302731379684852868824106513992400957885714467875167608924841 [287452198503793,316136700872874,353555841282945,404415791946479,477543726618463,591662784848015]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4105 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s865) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s865 h 25895446249471 36 8310483428770834361197954020073275658095844696127411621791853463614566173250712613426803234624364537192510390272 4155241714386564969254940737545179917861918047498571937310998928978969594521127466256443968362413464601010445153 [130327740164251,147300284836596,170860254585049,205766188227904,262813438632020,372853626086802,673767904750502]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4103 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n4104 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4105 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4106 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s824) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4102 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4103 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4106 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4026 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4027 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4102 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4110 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s322 FermatWindowSuccessorSieve.s869) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s322 FermatWindowSuccessorSieve.s869 h 70368206127103 35 126805978741334427288370752705697173475988292050710463124522841503495219086175940513401639297257496333254656 63402989370674933772503355308902218120372415065620522975887511122580917822176084802774970114755118143233871 [287444008256401,316126503153027,353542700170813,404398060941092,477518206213916,591622304549443]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4111 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s866) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s866 h 25895446249471 36 241863210184735159470311646853823039009071907140179563759847338683119238064147835757067946047320358912 120931605092400984691438558934996291155445969549030759248604989664266353732659315962869197209176125143 [130326103302714,147298134140942,170857275782071,205761737091946,262805950405833,372838068469066,673715410502858]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4109 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n4110 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4111 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4112 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s215 FermatWindowSuccessorSieve.s825) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4108 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s215 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4109 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4112 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4113 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s871) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4107 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4108 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4113 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4025 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n4026 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4107 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4013 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set456) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n4014 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4025 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4011 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n4012 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4013 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4114 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set454) : False:=by
  exact c.finish FermatRank56Midwindow.set181 FermatRank56Midwindow.set454 h 404616347647 39 11541431233968057033041743465359973072552416168331519101207361726884930912256 5770715617156090569733837094293998169241944552417671025600041900681700443049 [1308004320920,1389653896559,1487529203456,1607000505418,1756101818534,1947416297251,2201827043698,2556711820432,3086235634116,3961378043674]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4010 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n4011 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4114 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4008 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n4009 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4010 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4006 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n4007 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4008 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4117 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set211 FermatRank56Midwindow.set462) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4121 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set329 FermatRank56Midwindow.set452) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4123 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set333 FermatRank56Midwindow.set450) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4125 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set339 FermatRank56Midwindow.set448) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4126 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set444) : False:=by
  exact c.finish FermatRank56Midwindow.set313 FermatRank56Midwindow.set444 h 70368206127103 37 27906745858562576271854487351744371850958057623725101034525242372407068939123862325682696349816979456 13953372929283274479049674589452751068760631200204637619186439122136138491697212733098593968093750861 [259912193695748,280932184858904,307195821294227,340944832853785,385911134280554,448801865906299,543002391618779,699642780816176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4124 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set448) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4125 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4126 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4122 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set450) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4123 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4124 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4122
