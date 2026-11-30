import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryChildSieveSets33
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets22
import BinaryRank56Sets23
import FermatRank60Context
import FermatRank60Tree036
import FermatRank60Tree042
import FermatRank60Tree046
import FermatRank60Tree047
import FermatRank60Tree060

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1538 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set352 FermatRank56Midwindow.set831) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n1539 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1576 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1997 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s368 FermatWindowSuccessorSieve.s818) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s368 FermatWindowSuccessorSieve.s818 h 70368206127103 34 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445840624528924073654904836523019345636540995421127090323082456540936329452977287108577582873457 [336301956542842,379796411808746,440300160667346,530216074748001]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1999 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s379 FermatWindowSuccessorSieve.s1002) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s379 FermatWindowSuccessorSieve.s1002 h 51791489393023 34 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309823982788653352488610539744509055369262680715728587027084802052776237567454459648072517 [336301542536982,403464647105644,512136341004594,718005285237172]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2000 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1318) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1318 h 45114726186247 35 218018125327433954120412858752965780973961662928532763624775685409347685991598906125540389872992256 109009062663731554499780309783254305077816819895870897390960342505284191002878698752106113947560371 [261727525872706,304765598671270,369146360505561,475979932762821,687910318986936,1310140798478985]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1998 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1319) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n1999 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2000 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1996 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1320) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n1997 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1998 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2002 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821 h 51791682765247 35 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665933051854815978376097970793484516906056402436192373703045537773567456565235264511464937 [250507370104042,282372493382633,326408820124385,391235877662545,496127245130349,694832864081217]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2004 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004 h 51791489393023 35 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271683530551266093514129389521377141799614139691113790814197570375563958436377882397 [250507146952580,282372370570557,326408883794880,391236316822718,496128546521039,694836661931159]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2005 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321) : False:=by
  exact c.finish FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321 h 45114726186247 36 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [208884935304404,233056809801872,265599550876065,311772079300738,382405330540797,503941058905201,762400073024147]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2003 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1322) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n2004 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2005 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2001 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1323) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n2002 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2003 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1995 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set835) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n1996 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2001 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1537 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set836) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n1538 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1995 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1409 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set892) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473935649833∈X
  · exact n1410 c (admitChoice h (req 6473935649833 hp) (FermatRank56Midwindow.kill6473935649833 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1537 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1221 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set893) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n1222 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1409 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1219 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set894) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n1220 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1221 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1217 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set895) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n1218 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1219 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1215 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set896) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n1216 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1213 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set897) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n1214 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1215 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1211 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set898) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n1212 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1213 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1209 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set940) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:325865498407∈X
  · exact n1210 c (admitChoice h (req 325865498407 hp) (FermatRank56Midwindow.kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1207 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set941) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:119723583487∈X
  · exact n1208 c (admitChoice h (req 119723583487 hp) (FermatRank56Midwindow.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1209 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1205 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set942) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n1206 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1207 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1203 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set951) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n1204 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1205 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2007 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set280 FermatRank56Midwindow.set536) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2008 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set939) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2006 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set948) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n2007 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2008 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1202 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set951) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n1203 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2006 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set213 FermatRank56Midwindow.set955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n773 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1202 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2012 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set287 FermatRank56Midwindow.set530) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2014 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set299 FermatRank56Midwindow.set419) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2015 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set261 FermatRank56Midwindow.set813) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2015
