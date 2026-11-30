import BinaryChildSieveSets10
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets19
import BinaryRank56Sets20
import FermatRank58Clash00
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets16
import FermatRank60Tree002

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n145 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab513 lab1338) : False:=by
  exact c.finish lab513 lab1338 h 2887385612654527 34 19587078341774810116944056165002815065193377848426776985021740917438733708350788924586514710528 9793539170887423787604767571795105527889741953154495013557658946983449464228536510007940799183 [17778737352216134,21071953113154680,26235343541485187,35493694136259823]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n143 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab513 FermatRank58Midwindow.lab95) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n144 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n145 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n147 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab570 lab1340) : False:=by
  exact c.finish lab570 lab1340 h 2887385612654527 34 1934876157610730233125879315588097921418256741240985445237390199482661993777193654170951360258441740288 967438078805367341044957021712930128439382390066111201256599724010218035330786145578095292134380747753 [14786765828011324,16896914306580283,19916782101502454,24596319213361414,32822142467079964]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n148 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 lab1329) : False:=by
  exact c.finish FermatRank56Midwindow.set334 lab1329 h 2887385612654527 35 1586266434501218515077209504327761249447953455485168422403863982626271851334119398047744 793133217250611731465289971866882656452193117566613837593075597424986696550935011258903 [11220891374679580,12261762431459551,13599758629051261,15383287189817574,17879332166986075,21621443118350948]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n146 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 lab1340) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n147 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n142 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab95) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n143 c (admitChoice h (req 828648012613111 hp) (kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n146 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n136 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab96) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n137 c (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n142 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n134 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab97) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n135 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n136 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n132 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab98) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n133 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n134 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n130 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab99) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n131 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n132 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n128 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank58Midwindow.lab100) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n129 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n130 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n126 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1206) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n127 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n124 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1207) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n125 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n126 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n122 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1208) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:22557363029791∈X
  · exact n123 c (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n124 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n120 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1209) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n121 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n122 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n118 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1210) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5639340757447∈X
  · exact n119 c (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n120 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n116 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set334 FermatRank56Midwindow.set782) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n117 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n118 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n151 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set344 FermatRank56Midwindow.set441) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n153 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set355 FermatRank56Midwindow.set803) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n155 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set358 FermatRank56Midwindow.set439) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n157 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set362 FermatRank56Midwindow.set440) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n160 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab20 FermatWindowSuccessorSieve.s784) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n162 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab38 lab761) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n164 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab96 lab760) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n166 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab488 lab759) : False:=by
  exact c.finish lab488 lab759 h 828648012613111 33 60464879925335319785183728612128060044320523163780795163668443733833187305537301692842230008076304384 30232439962667740216602374239228984515827663565621112715923514070502563062004117092844476100815918143 [12420576517959842,22067496999129999,127408701116399511]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s419 lab752) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s419 lab752 h 828648012613111 34 472381874416682185821747879782250469096254087217037462216159716670571775824510169475329921938096128 236190937208342107714284784475971045949060992000067051654081211162376618564073788716519976620433729 [7913347333352120,10680464349046759,16994444417983485,45845558088717176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n165 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s419 lab759) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n166 c (admitChoice h (req 609883723038847 hp) (kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n167 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n163 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s419 lab760) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n164 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n161 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s419 lab761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n162 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n159 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s419 FermatWindowSuccessorSieve.s784) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n160 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n161 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n170 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab47 FermatWindowSuccessorSieve.s1214) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n172 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab115 lab909) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n172
