import BinaryChildSieveClash00
import BinaryChildSieveSets04
import BinaryChildSieveSets15
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets14
import FermatRank58Context

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n887 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set112 FermatRank56Midwindow.set427) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n889 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set131 FermatRank56Midwindow.set591) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n891 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set147 FermatRank56Midwindow.set577) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n893 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set169 FermatRank56Midwindow.set571) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n896 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set247 FermatRank56Midwindow.set583) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n898 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set269 FermatRank56Midwindow.set545) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n900 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set306 FermatRank56Midwindow.set421) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n902 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s186 FermatWindowSuccessorSieve.s1109) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s186 FermatWindowSuccessorSieve.s1109 h 4398113619967 33 29909979880564246413266938644486544633754866198156304583206907796258816 14954989940293255350836545453514220590880232727278885972583096812225093 [44332399852788,61894788674657,107030833451140]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n903 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set186 FermatWindowSuccessorSieve.s1151) : False:=by
  exact c.finish FermatRank56Midwindow.set186 FermatWindowSuccessorSieve.s1151 h 4398113619967 34 14954989940282123206633469322243272316877433099078152291603453898129408 7477494970151398630327078208563714713464836062018371464949791378929571 [24594579150344,28570235189923,34494726268100,44266247737566]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n901 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set579) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1567295250757∈X
  · exact n902 c (admitChoice h (req 1567295250757 hp) (FermatWindowSuccessorSieve.kill1567295250757 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n903 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n899 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set580) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:239447164927∈X
  · exact n900 c (admitChoice h (req 239447164927 hp) (FermatRank56Midwindow.kill239447164927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n901 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n897 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set581) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n898 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n899 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n895 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set583) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n896 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n897 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n907 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s174 FermatWindowSuccessorSieve.s630) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s174 FermatWindowSuccessorSieve.s630 h 1262237019103 32 1960210351432539017186275357943714675662392666028569733469631116243414024192 980105175717208593196710228841404822852819878248473830048963829981201484153 [33397806229210,186856702823309]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n908 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1080) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1080 h 1262237019103 33 957133960660419441985486014620954431475777668959262565170718318478229504 478566980332666891291384620252906251698786738657523650796419277241220879 [6427194061277,7369554528877,8732529769976]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n906 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s162 FermatWindowSuccessorSieve.s1082) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:239447164927∈X
  · exact n907 c (admitChoice h (req 239447164927 hp) (FermatRank56Midwindow.kill239447164927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n908 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n906
