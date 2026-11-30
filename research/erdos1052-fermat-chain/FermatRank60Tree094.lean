import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets00
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets14
import BinaryChildSieveSets16
import BinaryChildSieveSets23
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets04
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Tree092
import FermatRank60Tree093

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3038 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 lab743) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n3039 c (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3040 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3036 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 FermatWindowSuccessorSieve.s657) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:35184094183423∈X
  · exact n3037 c (admitChoice h (req 35184094183423 hp) (FermatWindowSuccessorSieve.kill35184094183423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3038 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3034 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s332 FermatWindowSuccessorSieve.s658) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n3035 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3036 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3045 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s950) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s950 h 25895446249471 34 8698277418889708194273714638479003651260183730098558635743871847884714418372608 4349138709445454693841492493348489709860219393025176591813206801626952606989989 [246206339428665,331729230363562,525780547450316,1393567463052739]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3033 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s951) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n3034 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3045 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3031 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s953) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n3032 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3033 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3029 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s234 FermatWindowSuccessorSieve.s954) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n3030 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3031 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3049 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab8 FermatWindowSuccessorSieve.s570) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3051 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab11 lab641) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3053 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab25 lab640) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3055 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab333 lab638) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3056 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s325 lab571) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s325 lab571 h 1219767446077951 33 1914238712356111770449084073247138856560311436682003493325242098960564224 957119356178057516934884776104130856616296862499506843431343406255645909 [19356951982573024,36158786425645991,475773547670530365]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3054 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s325 lab638) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n3055 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3056 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3052 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s325 lab640) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n3053 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3054 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3050 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s325 lab641) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:35184094183423∈X
  · exact n3051 c (admitChoice h (req 35184094183423 hp) (FermatWindowSuccessorSieve.kill35184094183423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3052 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3048 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s325 FermatWindowSuccessorSieve.s570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n3049 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3050 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3059 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab9 lab584) : False:=by
  exact c.finish lab9 lab584 h 46177537008388 32 15313909698848894163592672585977110852482491493456027946601936791684513792 7656954849424612897371299367842184823710182016859199710590568016030285413 [1477681184268433,143003407590321227046090093926]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3060 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab3 lab604) : False:=by
  exact c.finish lab3 lab604 h 35184094183423 33 7302241181778380471988998692501597810975309130409254048634498973696 3651120590889410297718790484097751372591685992438879073095651260733 [547514475256716,1004695534075623,9041825429934613]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3058 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab3 FermatWindowSuccessorSieve.s567) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n3059 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3060 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3061 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s273 lab605) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s273 lab605 h 25895446249471 34 3651120590889190235994499346250798905487654565204627024317249486848 1825560295444880219631220926312430230168572287621506914303100439597 [217708503387196,280718950140661,405379023221218,768817894980802]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3057 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s273 FermatWindowSuccessorSieve.s567) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n3058 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3061 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3047 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s273 FermatWindowSuccessorSieve.s572) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n3048 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3057 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3064 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab2 lab642) : False:=by
  exact c.finish lab2 lab642 h 35184094183423 33 47273702334333161607338981234114449705174696625485902238545353633320677016600576 23636851167168074764698827647035150925587686258340089052564221546123574820404613 [522112741362933,919994782748230,4873545621275969]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3065 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s313 lab916) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s313 lab916 h 35184094183423 34 957119356178055885224542036623569428280155718341001746662621049480282112 478559678089120545972261318225066680519379083725352957064490313649100813 [175706681234184,199900200823826,234157007310013,286404540241078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3063 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s313 FermatWindowSuccessorSieve.s934) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n3064 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3065 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3066 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s932) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3062 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s936) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n3063 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3066 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3046 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s938) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n3047 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3062 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3028 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s954) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n3029 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3046 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3018 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n3019 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3028 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3000 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s956) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n3001 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3018 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2998 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s9 FermatWindowSuccessorSieve.s957) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n2999 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3000 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2998
