import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryChildSieveSets33
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Sets06
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets22
import BinaryRank56Sets23
import FermatOrdinaryCountContext
import FermatRank62Tree066
import FermatRank62Tree079
import FermatRank62Tree086
import FermatRank62Tree088
import FermatRank62Tree089
import FermatRank62Tree121

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2892 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1316) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n2893 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2924 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2864 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1317) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n2865 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2892 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2798 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set352 FermatRank56Midwindow.set831) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n2799 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2864 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3951 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s368 FermatWindowSuccessorSieve.s818) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s368 FermatWindowSuccessorSieve.s818 h 70368206127103 36 114304286891669692937883016889874923375276412333474585575306394551896079593163407294747319925731363913728 57152143445840624528924073654904836523019345636540995421127090323082456540936329452977287108577582873457 [356084424574774,402814376160791,467818920709055,564423563441420,723069614526390,1031792416956156,1894676246182679]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3953 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s379 FermatWindowSuccessorSieve.s1002) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3955 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s390 FermatWindowSuccessorSieve.s1034) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3957 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s396 FermatWindowSuccessorSieve.s1287) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s396 FermatWindowSuccessorSieve.s1287 h 61299643920583 36 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007587469393569406328217238486743509238140351533982532638504599757593257581732433890133477604147439 [314633973229743,356759307612158,415688318347903,503980358888856,650863778877435,943622360226252,1813914521465989]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3958 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1291) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1291 h 61298357828293 37 218018125327433954120412858752965780973961662928532763624775685409347685991598906125540389872992256 109009062663731554499780309783254305077816819895870897390960342505284191002878698752106113947560371 [276683384494004,306609456216938,346193403657361,401010040489966,481947022006318,613513334349721,864835795304683,1535995747142732]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3956 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1292) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n3957 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3958 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3954 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1318) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n3955 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3956 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3952 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1319) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n3953 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3954 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3950 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1320) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n3951 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3952 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3960 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821 h 51791682765247 37 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665933051854815978376097970793484516906056402436192373703045537773567456565235264511464937 [264822076967130,298982640052199,346191172859196,415688120016454,528135454493598,741155055019965,1298824749772654,6579507642190938]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3962 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004 h 51791489393023 37 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271683530551266093514129389521377141799614139691113790814197570375563958436377882397 [264821841064156,298982510015884,346191240388509,415688586624138,528136839844977,741159106059903,1298841515040729,6580056274415343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3964 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s385 FermatWindowSuccessorSieve.s1035) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s385 FermatWindowSuccessorSieve.s1035 h 51791489393023 37 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271687880785400550981769079016128952431717822112100924124339721040338793258494643357 [246374341790550,275082595648409,313728041177845,368550097132861,452394340135615,596602889931047,903031159566422,1997252458651374]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3965 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1296) : False:=by
  exact c.finish FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1296 h 51791489393023 38 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [220489653932427,241773974044372,269204559242712,305892950801426,357477349788616,435340524371863,566426440444302,833639308183867,1678025528680718]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3963 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n3964 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3965 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3961 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1322) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n3962 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3963 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3959 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1323) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n3960 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3961 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3949 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set835) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n3950 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3959 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2797 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set836) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n2798 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3949 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2579 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set892) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473935649833∈X
  · exact n2580 c (admitChoice h (req 6473935649833 hp) (FermatRank56Midwindow.kill6473935649833 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2797 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2177 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set893) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n2178 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2579 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2175 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set894) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2176 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2177 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2173 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set895) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n2174 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2175 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2171 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set896) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2172 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2173 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2169 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set897) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n2170 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2171 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2167 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set898) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n2168 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2169 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2165 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set940) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:325865498407∈X
  · exact n2166 c (admitChoice h (req 325865498407 hp) (FermatRank56Midwindow.kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2167 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2163 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set941) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:119723583487∈X
  · exact n2164 c (admitChoice h (req 119723583487 hp) (FermatRank56Midwindow.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2161 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set942) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n2162 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2159 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set951) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n2160 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2161 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2159
