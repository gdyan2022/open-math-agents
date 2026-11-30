import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets12
import FermatRank58Context
import FermatRank58Tree068

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1129 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra52 FermatNineWindowBoxes.extra177) : False:=by
  exact c.finish FermatNineWindowBoxes.extra52 FermatNineWindowBoxes.extra177 h 178512532615 32 8419039352683421829059034602418948340725223637702957206907502253449437609292392824832 4209519676365292002169055467106656524921800546945836341748568486267056838853237743941 [5712401043700,2734384678867854679481061]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1131 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra71 FermatNineWindowBoxes.extra200) : False:=by
  exact c.finish FermatNineWindowBoxes.extra71 FermatNineWindowBoxes.extra200 h 325865498407 32 2207068004898521781697415547214611112850595967007947900748608914956939947487732889773146112 1103534002455443332703229447388359241831415143801694630259776411321700697691943749434623319 [5711835049891,12235303472611]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1132 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra199) : False:=by
  exact c.finish FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra199 h 325865498407 33 64232172795741438515159870929099642492105282880424173026332872417064190744723456 32116086398985319115464674428037061223458913899474462308852968485718797811358769 [950862180422,1011486880986,1085136162640]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1130 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra200) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n1131 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1132 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1128 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra203) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n1129 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1130 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1126 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra204) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1127 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1124 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatNineWindowBoxes.extra206) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1125 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1126 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1122 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra5 FermatRank56Midwindow.set498) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1123 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1124 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1135 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra25 FermatNineWindowBoxes.extra154) : False:=by
  exact c.finish FermatNineWindowBoxes.extra25 FermatNineWindowBoxes.extra154 h 90719352565 32 3920360882905316905879724182010140378235517822324743154330095818671235530752 1960180441474265534406322721047499251350363553336635770198664643828178957419 [2903019282106,1427892105054664606694900]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1137 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra35 FermatNineWindowBoxes.extra153) : False:=by
  exact c.finish FermatNineWindowBoxes.extra35 FermatNineWindowBoxes.extra153 h 77379220484 32 8419039352683421829059034602418948340725223637702957206907502253449437609292392824832 4209519676396112078692658423451811170996043562823923638276714941029314130887088403433 [2476135055505,416133228269350053123722]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1138 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra9 FermatNineWindowBoxes.extra151) : False:=by
  exact c.finish FermatNineWindowBoxes.extra9 FermatNineWindowBoxes.extra151 h 34360131583 33 490045110363164613234965522751267547279439727790592894291261977333904441344 245022555199010795005936127990566388468215669235432477103364050497011321879 [463938360077,761421775358,2398797049027]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1136 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra9 FermatNineWindowBoxes.extra153) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1137 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1138 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1134 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra9 FermatNineWindowBoxes.extra154) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1135 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1136 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1139 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set99 FermatNineWindowBoxes.extra205) : False:=by
  exact c.finish FermatRank56Midwindow.set99 FermatNineWindowBoxes.extra205 h 16636960663 34 14954989940282123206633469322243272316877433099078152291603453898129408 7477494972141534048139776472883743882948426733335594916865250962203599 [127087393635,159093415585,217216924503,355459590872]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1133 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set99 FermatNineWindowBoxes.extra207) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1134 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1139 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1121 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set99 FermatRank56Midwindow.set498) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1122 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1133 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1121
