import BinaryChildSieveClash00
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets08
import BinaryChildSieveSets21
import BinaryChildSieveSets22
import BinaryChildSieveSets23
import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import FermatRank60Context
import FermatRank60Tree066

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2168 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s878) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2169 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2170 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2166 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s879) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n2167 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2168 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2180 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s232 FermatWindowSuccessorSieve.s906) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2182 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s255 FermatWindowSuccessorSieve.s904) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2183 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s212 FermatWindowSuccessorSieve.s889) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s212 FermatWindowSuccessorSieve.s889 h 70369549481983 32 67476430389785074828295176647762764636227468452962111922524468572955451871336986016831861160187744534770626982193927047610368 33738215194893155314712226697388713028432874480217201727779464932362017434621290326843071670971334551854818892960361250622693 [1747243728233895,7553849458756449]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2181 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s212 FermatWindowSuccessorSieve.s904) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2182 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2183 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2179 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s212 FermatWindowSuccessorSieve.s906) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2180 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2181 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2185 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s905) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s905 h 54591025307423 32 1963792624792474311296928656626004944012598774150712706429797687660477349272361336888607664320519929111994358038528 981896312396255142053864608031244776331319285126297081728577264044193325386694552452078700640174194267230630200883 [1746912809837563,625332791487266579022507850849]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2187 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s242 FermatWindowSuccessorSieve.s903) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s242 FermatWindowSuccessorSieve.s903 h 70369549481983 32 73100900713190741986056108784519385082486906004767326557745924702940117212259145404548390751263631102726793688513276744302592 36550450356596679816930317781750338450018680425143261569177184367876419427290830356464250002799234866645850550107142596454939 [893637722682511,1435317939920288]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2188 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s192 FermatWindowSuccessorSieve.s888) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s192 FermatWindowSuccessorSieve.s888 h 70369549481983 33 15342129881191205557007255129890663625098427923052443018982794434847479291190322944442247377504061946187455922176 7671064940597487442298487910138293137017101016535076704390625193445299866083265311918844749232434888432802525979 [134318462385740,138244423921053,142683961467720]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2186 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s192 FermatWindowSuccessorSieve.s903) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2187 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2188 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2184 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s192 FermatWindowSuccessorSieve.s905) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2185 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2178 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s192 FermatWindowSuccessorSieve.s906) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2179 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2184 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2191 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s227 FermatWindowSuccessorSieve.s919) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s227 FermatWindowSuccessorSieve.s919 h 10012241441969 32 32946973045350296695079812208804316162767276355261723629717304642180363151849848979028938723560856083016617535593720578048 16473486522676793682065462222622400206318930075213887188774664155564977071790990847226683246889958151133843589273116595073 [320391726143035,23112515741879496129815901704]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2194 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s321 FermatWindowSuccessorSieve.s914) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2195 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s248 FermatWindowSuccessorSieve.s912) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s248 FermatWindowSuccessorSieve.s912 h 25895446249471 32 1226429601059755127500332325197379179716060639213678467401839851860962181535389530427515734086352211954765606699623962806941355343872 613214800529949535790308139587332206243404727722275419247633693536442813689029861115230625142098789158642185526197922635662805257209 [272645788256786,393642935782947]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2193 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s248 FermatWindowSuccessorSieve.s917) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n2194 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2195 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2196 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s201 FermatWindowSuccessorSieve.s897) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s201 FermatWindowSuccessorSieve.s897 h 6473861562367 33 257398226916799192930311032881283720021619346525482215857166442517034087123826945148663583777819188148567324496825942016 128699113458441712538581552238736671871771470312836461098641325654635747563908231571851300314314775863752145643995635449 [100842039597715,185209666508750,1693078134949930]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2192 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s201 FermatWindowSuccessorSieve.s917) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2193 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2196 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2190 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s201 FermatWindowSuccessorSieve.s919) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2191 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2192 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2199 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s259 FermatWindowSuccessorSieve.s918) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s259 FermatWindowSuccessorSieve.s918 h 8519929039399 32 35693254540520679059978263898326446475114530603362290764726331545448887663339680683362810382538660532024007782358436544512 17846627270262434221997449487580329247364868543353306683319554907643420505383769318386654810867143261936105893009316599679 [272637729260780,3718314869539590779219335300]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2200 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s217 FermatWindowSuccessorSieve.s898) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s217 FermatWindowSuccessorSieve.s898 h 6473861562367 33 7491160050019356666070039277911732853245490235098923914848855179747613368297150223875855105972656396813991936 3745580025010904066387175794883893201365293184685606613289196738351548217655321041571752037015775406083157119 [100840970516084,185205947606439,1692757392681749]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2198 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s217 FermatWindowSuccessorSieve.s918) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2199 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2201 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s916) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2197 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s918) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2198 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2201 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2189 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s919) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2190 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2177 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s920) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n2178 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2189 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2165 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s921) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2199006445567∈X
  · exact n2166 c (admitChoice h (req 2199006445567 hp) (FermatRank56Midwindow.kill2199006445567 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2177 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2163 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s923) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:567712300543∈X
  · exact n2164 c (admitChoice h (req 567712300543 hp) (FermatWindowSuccessorSieve.kill567712300543 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2161 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s156 FermatWindowSuccessorSieve.s924) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n2162 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2202 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s119 FermatWindowSuccessorSieve.s922) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s119 FermatWindowSuccessorSieve.s922 h 404616347647 35 1703240614731314898601574434007026257818764536359747546819127377353037447971354195893566681645056 851620307390914427089697024223781838309856272446584380280142392913450623690194073002355912496897 [1180137663650,1250640034837,1335242975603,1438646711121,1567901599011]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2160 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s119 FermatWindowSuccessorSieve.s924) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2161 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2202 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2160
