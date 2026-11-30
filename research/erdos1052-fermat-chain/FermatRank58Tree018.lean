import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Clash00
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Tree017

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab50 lab50) : False:=by
  exact c.finish lab50 lab50 h 3000000000000001 32 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335292480592754906335110623036386818021381710180668063623856544987989176746957421680399369751 [64029729239093679,186259442835788213]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n340 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set400 lab56) : False:=by
  exact c.finish FermatRank56Midwindow.set400 lab56 h 2325376196328721 33 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010477893691307879936399126504813844419368916882899085531607894539515584858425027470488613211 [32157077739471355,53675541164989248,186593260005472529]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set400 lab62) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n339 c (admitChoice h (req 1899534375366751 hp) (kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n340 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set400 FermatRank56Midwindow.set704) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n337 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n338 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n342 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab35 FermatRank56Midwindow.set692) : False:=by
  exact c.finish lab35 FermatRank56Midwindow.set692 h 1899534375366751 33 33241426491168372107082662597282279843689474831341443645314915763092250712126505749945159331940269118784708542464 16620713245584209541313726161315637769088983467881159274519981013165882337422929210683761636891416030590693461797 [23351875515629787,36088139489972362,86045831622014459]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n343 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 lab60) : False:=by
  exact c.finish FermatRank56Midwindow.set374 lab60 h 1899534375366751 34 27252265665929244265051607344120722621745207866066595453096960676168460748949863265692548734124032 13626132832964652559559536342672168963297078535922157005628360532930755069126876765565239118653147 [15226213649059995,19337301018614019,27116311086115526,47425504962627178]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n341 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set692) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n342 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n343 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set704) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n336 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n341 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set706) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n334 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n335 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set708) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n332 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n333 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n329 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set710) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n330 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n331 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set713) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n328 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n329 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n325 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set716) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n326 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n327 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n323 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set722) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n324 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n325 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n347 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set401 FermatRank56Midwindow.set515) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n349 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set514 FermatRank56Midwindow.set514) : False:=by
  exact c.finish FermatRank56Midwindow.set514 FermatRank56Midwindow.set514 h 3714145660168825 32 851620307365657449300787217003513128909382268179873773409563688676518723985677097946783340822528 425810153682828839295911755324729734332720691092622977248314535109108723691050836019018856587233 [118852661125402405,524141835352118333151899065379325]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n349
