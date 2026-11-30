import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets19
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets19
import BinaryRank56Sets20
import FermatRank58Clash00
import FermatRank58Context
import FermatRank58Sets02
import FermatRank58Tree002

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n96 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 lab101) : False:=by
  exact c.finish FermatRank56Midwindow.set330 lab101 h 828648012613111 33 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929329175275078841220602412794860196108989563489672762243522251372502861196442044142113 [10591478036535326,16763340134207333,44150586236969665]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n94 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set786) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n95 c (admitChoice h (req 360917808476671 hp) (kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n96 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n92 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set787) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n93 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n94 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n90 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set788) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n91 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n92 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n88 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set789) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n89 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n90 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n86 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set790) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n87 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n88 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n84 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set791) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n85 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n86 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n82 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set792) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n83 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n84 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n80 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set793) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n81 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n82 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n78 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set795) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:22557363029791∈X
  · exact n79 c (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n80 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n76 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set797) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n77 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n78 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n74 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set799) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5639340757447∈X
  · exact n75 c (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n76 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n72 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set805) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n73 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n74 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n70 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set330 FermatRank56Midwindow.set807) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n71 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n72 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n99 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s260 FermatRank56Midwindow.set782) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n101 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s301 FermatWindowSuccessorSieve.s783) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n101
