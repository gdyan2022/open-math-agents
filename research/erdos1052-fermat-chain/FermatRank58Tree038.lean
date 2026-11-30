import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets11
import FermatRank58Context
import FermatRank58Tree037

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n629 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n630 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n631 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n638 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set454) : False:=by
  exact c.finish FermatRank56Midwindow.set181 FermatRank56Midwindow.set454 h 404616347647 35 11541431233968057033041743465359973072552416168331519101207361726884930912256 5770715617156090569733837094293998169241944552417671025600041900681700443049 [1173850031595,1243374539027,1326715235515,1428444893705,1555404467844]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n628 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set458) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n629 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n638 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n626 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set461) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n627 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n628 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n624 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set181 FermatRank56Midwindow.set463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n625 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n626 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n641 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set211 FermatRank56Midwindow.set462) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n645 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set329 FermatRank56Midwindow.set452) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n647 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set333 FermatRank56Midwindow.set450) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n649 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set339 FermatRank56Midwindow.set448) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n650 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set444) : False:=by
  exact c.finish FermatRank56Midwindow.set313 FermatRank56Midwindow.set444 h 70368206127103 33 27906745858562576271854487351744371850958057623725101034525242372407068939123862325682696349816979456 13953372929283274479049674589452751068760631200204637619186439122136138491697212733098593968093750861 [231813578161072,249717497652359,272087727432030]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n648 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set448) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n649 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n650 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n646 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set450) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n647 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n648 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n644 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set452) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n645 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n646 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n651 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set457) : False:=by
  exact c.finish FermatRank56Midwindow.set250 FermatRank56Midwindow.set457 h 3236980172827 34 851646296953203621577590556388683222990663379630282624344642406384493070651973337575765879816192 425823148477714841290866688819998073967269544122315582226903603047576663548320059497262759006693 [13007718136473,14317306174757,16032281387396,18375346256503]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n643 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n644 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n651 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n652 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set455) : False:=by
  exact c.finish FermatRank56Midwindow.set196 FermatRank56Midwindow.set455 h 404616347647 35 24785413039081539298081398505121269522624272741955756600060374728535497677095615594496 12392706519933826334292755844048132841824258954595663684946771551244401636065429457843 [1103516984883,1162580046962,1232547267965,1316745410693,1420007731989]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n652
