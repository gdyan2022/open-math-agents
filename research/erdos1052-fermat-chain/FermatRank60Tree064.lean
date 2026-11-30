import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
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
import FermatRank60Context
import FermatRank60Tree063

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2083 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s865) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s865 h 25895446249471 34 8310483428770834361197954020073275658095844696127411621791853463614566173250712613426803234624364537192510390272 4155241714386564969254940737545179917861918047498571937310998928978969594521127466256443968362413464601010445153 [123087310155126,138883125703077,160809651374163,193295510153486,246387598717519]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2081 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s246 FermatWindowSuccessorSieve.s872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n2082 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2083 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2084 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s824) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2080 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2081 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2084 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2066 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s199 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2067 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2080 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2088 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s322 FermatWindowSuccessorSieve.s869) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s322 FermatWindowSuccessorSieve.s869 h 70368206127103 33 126805978741334427288370752705697173475988292050710463124522841503495219086175940513401639297257496333254656 63402989370674933772503355308902218120372415065620522975887511122580917822176084802774970114755118143233871 [271018636356035,297530826496967,332115869857430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2089 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s866) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s866 h 25895446249471 34 241863210184735159470311646853823039009071907140179563759847338683119238064147835757067946047320358912 120931605092400984691438558934996291155445969549030759248604989664266353732659315962869197209176125143 [123085764230341,138881097904317,160806847794891,193291328783343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2087 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s257 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n2088 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2089 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2090 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s215 FermatWindowSuccessorSieve.s825) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2086 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s215 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2087 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2090 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2091 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s871) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2085 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2086 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2091 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2065 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s874) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2066 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2085 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2053 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set456) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n2054 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2065 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2051 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n2052 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2053 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2092 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set454) : False:=by
  exact c.finish FermatRank56Midwindow.set181 FermatRank56Midwindow.set454 h 404616347647 37 11541431233968057033041743465359973072552416168331519101207361726884930912256 5770715617156090569733837094293998169241944552417671025600041900681700443049 [1240927176258,1316514217793,1407122219485,1517722699562,1655753143189,1832862397413,2068382980444]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2050 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2051 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2092 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2048 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n2049 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2050 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2046 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2047 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2048 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2095 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set211 FermatRank56Midwindow.set462) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2099 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set329 FermatRank56Midwindow.set452) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2101 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set333 FermatRank56Midwindow.set450) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2103 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set339 FermatRank56Midwindow.set448) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2104 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set444) : False:=by
  exact c.finish FermatRank56Midwindow.set313 FermatRank56Midwindow.set444 h 70368206127103 35 27906745858562576271854487351744371850958057623725101034525242372407068939123862325682696349816979456 13953372929283274479049674589452751068760631200204637619186439122136138491697212733098593968093750861 [245862885928410,265324841255631,289641774363129,320889254450621,362522580687793,420751749287156]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2102 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set448) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2103 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2104 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2100 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set450) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2101 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2102 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2098 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set452) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2099 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2100 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2105 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set457) : False:=by
  exact c.finish FermatRank56Midwindow.set250 FermatRank56Midwindow.set457 h 3236980172827 36 851646296953203621577590556388683222990663379630282624344642406384493070651973337575765879816192 425823148477714841290866688819998073967269544122315582226903603047576663548320059497262759006693 [13772878026854,15185021700499,17034298974108,19560852466600,23220154690087,28994095261110,39460532252964]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2097 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n2098 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2105 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2106 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set455) : False:=by
  exact c.finish FermatRank56Midwindow.set196 FermatRank56Midwindow.set455 h 404616347647 37 24785413039081539298081398505121269522624272741955756600060374728535497677095615594496 12392706519933826334292755844048132841824258954595663684946771551244401636065429457843 [1166575098305,1230967108549,1307247102388,1399041998862,1511621134053,1652944640175,1835632380628,2080958147473]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2096 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2097 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2106 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2094 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n2095 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2096 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2094
