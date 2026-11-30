import BinaryChildSieveClash00
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets26
import BinaryChildSieveSets29
import BinaryChildSieveSets30
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets12
import BinaryRank56Sets15
import FermatRank60Context
import FermatRank60Tree069

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2253 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatRank56Midwindow.set510) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1567295250757∈X
  · exact n2254 c (admitChoice h (req 1567295250757 hp) (FermatWindowSuccessorSieve.kill1567295250757 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2269 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2251 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatRank56Midwindow.set511) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:325865498407∈X
  · exact n2252 c (admitChoice h (req 325865498407 hp) (FermatRank56Midwindow.kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2253 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2249 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatRank56Midwindow.set512) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2250 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2251 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2247 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatRank56Midwindow.set513) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2248 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2249 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2245 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatRank56Midwindow.set629) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2246 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2247 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2273 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s167 FermatWindowSuccessorSieve.s719) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2277 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s230 FermatWindowSuccessorSieve.s778) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s230 FermatWindowSuccessorSieve.s778 h 5205866737076 32 1157121613877610369853249449075630391754456262863253576549079659701738233083085295055829276295168 578560806938916321234209842946499299845235025845170535056108177327174466006280915732896600632339 [166587735586461,9436548987896949907841164270]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2279 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s776) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s776 h 5213778052177 32 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007589518875516566135596303925592184135990390751871131089880581551133277465780761665020760135438587 [152685132663552,1743322115767895]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2280 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s735) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s735 h 5213778052177 33 9040012608418831014478511320903362435581689553619168566789684841419829945961603867623666221056 4520006304211311458725583069557925308640534561399833472188343758728484151078049615891876198907 [78673008837323,140561588314977,864503870385366]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2278 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s776) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2279 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2280 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2276 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2277 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2278 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2283 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s777) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s777 h 5213778052177 32 1253573013873587847484419594560180164172376182299313727041391418716078957334450491173536941473792 626786506936925288858713249259218190453578844163715001857187529214133077784319564086704296002797 [152682605213953,1742982056174207]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2284 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s736) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s736 h 5213778052177 33 263094979771356932158094831325592135647663238678217412715859445420294925290387275776 131547489885733645144083170192464023806094017787283002853184251393061906914140148717 [78672358138296,140559446298116,864420237641858]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2282 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2283 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2284 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2285 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s775) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s775 h 4764716586241 34 2055429529463726032485115869731188559747369052173573536842651917346054103831150592 1027714764732527770840480579943648924599331969034399667729929848370668476744418821 [52564212583260,75523196776211,140922124182103,1802357093461306]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2281 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2282 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2285 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2275 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2276 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2281 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2286 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1191) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1191 h 4398113619967 35 1027714764731863016242557934865594279873684526086786768421325958673027051915575296 513857382366591747947813235753448901175035589723139732453709257202476672020373987 [27240114364559,32151312911457,39752839632313,53089196381340,82581010349784]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2274 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1197) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1567295250757∈X
  · exact n2275 c (admitChoice h (req 1567295250757 hp) (FermatWindowSuccessorSieve.kill1567295250757 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2286 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2272 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s152 FermatWindowSuccessorSieve.s1201) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2273 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2274 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2287 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s114 FermatWindowSuccessorSieve.s1199) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2271 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s114 FermatWindowSuccessorSieve.s1201) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2272 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2287 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2290 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s161 FermatWindowSuccessorSieve.s674) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s161 FermatWindowSuccessorSieve.s674 h 1262237019103 35 250906924983364994199843245816795478484786261251656925884112782879156995096576 125453462492314349950184593471268214903447864731071476094030226463696149476459 [6949198987396,8010729722067,9559500432318,12030893819819,16599067687781]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2291 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1056) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1056 h 325865498407 36 7840841405730156068745101431774858702649570664114278933878524464973656096768 3920420702984213218205689905522832674197912856670095815550780646958317328983 [1184663847962,1281130725791,1402011808894,1557918093165,1766651398176,2060538170065]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2289 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s120 FermatWindowSuccessorSieve.s1058) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n2290 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2291 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2292 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatWindowSuccessorSieve.s1057) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2288 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatWindowSuccessorSieve.s1058) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2289 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2292 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2270 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set628) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2271 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2288 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2244 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set629) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2245 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2270 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2242 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set630) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2243 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2244 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2240 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set631) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2241 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2242 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2238 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set95 FermatRank56Midwindow.set632) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2239 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2240 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2238
