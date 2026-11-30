import BinaryChildSieveSets04
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23
import FermatRank58Context
import FermatRank58Tree002
import FermatRank58Tree006

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n145 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s184 FermatWindowSuccessorSieve.s785) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s184 FermatWindowSuccessorSieve.s785 h 2199006445567 34 756390778780564553774456741489296555255867698423942767335826865494857717196521472 378195389391035891772142220672856837848660861905281605830175312388078108935515567 [17062618449694,21457701899171,29543229220882,49331033157162]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n146 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set266 FermatWindowSuccessorSieve.s1215) : False:=by
  exact c.finish FermatRank56Midwindow.set266 FermatWindowSuccessorSieve.s1215 h 2199006445567 35 378195389390282276887228370744648277627933849211971383667913432747428858598260736 189097694695652073404040941568878215604374889551714882968204345639744160049637607 [12953545611401,15129858022664,18410439613778,23921469802001,35109193436698]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n144 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set810) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1409835189361∈X
  · exact n145 c (admitChoice h (req 1409835189361 hp) (FermatRank56Midwindow.kill1409835189361 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n146 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n64 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set811) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n65 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n144 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n62 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set812) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n63 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n64 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n147 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set784) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n61 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set812) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n62 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n147 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n148 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set935) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n60 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set937) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n61 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n153 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set291 FermatRank56Midwindow.set535) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n155 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set301 FermatRank56Midwindow.set443) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n156 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set865) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n154 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set866) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n155 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n156 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set276 FermatRank56Midwindow.set868) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n153 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n154 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set286 FermatRank56Midwindow.set663) : False:=by
  exact c.finish FermatRank56Midwindow.set286 FermatRank56Midwindow.set663 h 404616347647 35 24204504920978065720782615727657489768187766349566168554746459695835446950288687104 12102252460683282188318201009477766632931129732751149910289550357295961570106093901 [2180593573447,2503829650921,2970906304401,3705314250585,5028575658196]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n159 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set856) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n159
