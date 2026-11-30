import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets15
import BinaryChildSieveSets17
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets28
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets14
import FermatOrdinaryCountContext
import FermatRank62Tree154
import FermatRank62Tree156

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4979 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set69 FermatRank56Midwindow.set559) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n4980 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5027 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4915 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set69 FermatRank56Midwindow.set560) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n4916 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4979 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5051 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s45 FermatWindowSuccessorSieve.s749) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5053 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s50 FermatWindowSuccessorSieve.s708) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5055 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s86 FermatWindowSuccessorSieve.s755) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5057 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s127 FermatWindowSuccessorSieve.s754) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5059 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s158 FermatWindowSuccessorSieve.s625) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5060 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s750) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s750 h 1567295250757 37 239276187979633910974241981293628965514778999485770978490324294286966784 119638093992823081665103434394642850179192410973234189943520772661859493 [1472529499977]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5058 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s752) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n5059 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5060 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5056 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s754) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n5057 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5058 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5054 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s755) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n5055 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5056 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5052 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatWindowSuccessorSieve.s758) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n5053 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5054 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5050 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s24 FermatRank56Midwindow.set428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n5051 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5052 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5063 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s54 FermatWindowSuccessorSieve.s680) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5066 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s141 FermatWindowSuccessorSieve.s745) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5067 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s90 FermatWindowSuccessorSieve.s743) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s90 FermatWindowSuccessorSieve.s743 h 1567295250757 36 31362408510866575979215844972118535767953113020598973692683785900781310312448 15681204255485739301133152158745076319764746631810291966794022227411654650301 [10762807197412,12930347897237,16434898246190,23065202761367,40369137246235,200461853070396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5065 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s90 FermatWindowSuccessorSieve.s745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n5066 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5067 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5068 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s744) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5064 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n5065 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5068 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5062 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s747) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n5063 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5064 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5069 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s756) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5061 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s760) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n5062 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5069 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5049 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set114 FermatRank56Midwindow.set428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n5050 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5061 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5074 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s101 FermatWindowSuccessorSieve.s1146) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5076 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s131 FermatWindowSuccessorSieve.s1145) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5077 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1144) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5075 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1145) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n5076 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5077 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5073 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1146) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n5074 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5075 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5078 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1155) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5072 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1156) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n5073 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5078 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5079 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatWindowSuccessorSieve.s1159) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5071 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatRank56Midwindow.set592) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n5072 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5079 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n5071
