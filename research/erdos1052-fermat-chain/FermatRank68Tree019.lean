import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import FermatErasedOrdinaryContext
import FermatMiddle16Sets00
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets08
import FermatRank60Sets15
import FermatRank62Sets09
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank68Extra0070
import FermatRank68Sets05
import FermatRank68Tree018

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n651 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab683 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n652 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n653 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n657 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1767 FermatRank62Midwindow.lab1767) : False:=by
  exact _c.completeState row657 (by simpa only [same657] using h) (close657)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n659 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1777 FermatRank62Midwindow.lab1777) : False:=by
  exact _c.completeState row659 (by simpa only [same659] using h) (close659)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n660 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set396) : False:=by
  exact _c.completeState row660 (by simpa only [same660] using h) (close660)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n658 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank62Midwindow.lab1777) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n659 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n660 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n656 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank60Midwindow.lab1249) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n657 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n658 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n650 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank58Midwindow.lab64) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n651 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n656 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n646 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set698) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n647 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n650 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n663 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab36 FermatRank58Midwindow.lab36) : False:=by
  exact _c.completeState row663 (by simpa only [same663] using h) (close663)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab30) : False:=by
  exact _c.completeState row664 (by simpa only [same664] using h) (close664)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n662 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab36) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n663 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n664 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab422 lab422) : False:=by
  exact _c.finish lab422 lab422 h 3000000000000001 42 507216175460707266232550507305526341512267495175876888556310416453182945696728653278989873383588951566057472 253608087730355013542223237090433498266983467736369948153010624276519589568224235584242250053105691488425449 [7716125374370829,8023776901555513,8374368214915625,8777563588903697,9246162647216311,9797484080555613,10455553116310461,11254695805714464,12245722407638767,13507172592511798,15167220551739020,17450241361731061,20787911845958743]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n668 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l3 lab433) : False:=by
  exact _c.finish FermatMiddleCardQuota.l3 lab433 h 2325376196328721 43 15850505483147102069767203353297698172258359224246152767384700514161967053022770414968433543237154736439296 7925252741573598345402594289832524266482031146549750350529258520141429779530559155045696230337740626573989 [7203173314181424,7581838840400969,8024244480830011,8547963138755651,9177681140642647,9949202845107472,10916503848712413,12164933862089448,13837888369031614,16196262928318530,19769810515754030,25823657563156250,38312478189726941,79135228029077439]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l3 FermatRank58Midwindow.lab63) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n667 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n668 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n670 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l10 FermatMiddleCardQuota.l10) : False:=by
  exact _c.finish FermatMiddleCardQuota.l10 FermatMiddleCardQuota.l10 h 3000000000000001 43 415830228205887426416400008302496644975284310634703990922638519861581408196131395481827803136 207915114102945015375319805179414457117297858586742003260771970446847909810442665451007973399 [6865746931002777,7083058941848510,7326258496855663,7600264400531917,7911325859617433,8267504900057484,8679385112769171,9161141117185079,9732202781144023,10419939503757223,11264176997505769,12325193458660683,13698782692603475,15546929595736722]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n672 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l15 FermatMiddleCardQuota.l15) : False:=by
  exact _c.finish FermatMiddleCardQuota.l15 FermatMiddleCardQuota.l15 h 3000000000000001 43 25989389262867964151025000518906040310955269414668999432664907491348838012258212217614237696 12994694631434064713735172281625901611314663866555015564030019338020465340001182332123022579 [6761663683999358,6969741652745306,7202187369758359,7463547581254509,7759575215304372,8097657769897537,8487442237166435,8941770468108526,9478121137316750,10120910178034486,10905311639100205,11883916463438933,13139035778091632,14807149294396396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n673 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set380) : False:=by
  have cap:(FermatRank56Midwindow.set380:Finset ℕ).card<16:=by decide +kernel
  exact (not_lt_of_ge _card) ((Finset.card_le_card h.upper).trans_lt cap)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n671 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatMiddleCardQuota.l15) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n672 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n673 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n669 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatMiddleCardQuota.l22) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n670 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n671 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n666 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n669 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n661 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n662 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n665 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n645 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n646 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n661 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n640 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n645 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n678 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab48 FermatRank58Midwindow.lab48) : False:=by
  exact _c.finish FermatRank58Midwindow.lab48 FermatRank58Midwindow.lab48 h 3000000000000001 41 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294331649777480552219392085892552339401195333752597648197319367642115986547465691403568725625399 [10193231683084017,10843212869405975,11622327287836825,12573302073509034,13760050940147832,15282664336046337,17307224628422176,20130927600578895,24343280973480308,31302674480296557,44996430737789822,84362034503736506]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab785 FermatRank62Midwindow.lab785) : False:=by
  exact _c.finish FermatRank62Midwindow.lab785 FermatRank62Midwindow.lab785 h 3000000000000001 42 7925252741573551034883601676648849086129179612123076383692350257080983526511385207484216771618577368219648 3962626370786793925286181897817563547594704004360303654519843468197293551829257784160011897701498034612287 [9041270891245234,9508279784650298,10053540222960834,10698518246715425,11473321538040301,12421534666169760,13608709969295369,15138203390495036,17183016633201490,20056344604126150,24389662124725287,31674736426325638,46485348977661174]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n677 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab785 FermatRank58Midwindow.lab48) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1604910353022967∈X
  · exact n678 _c _card _cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n679 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n681 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1765 FermatRank62Midwindow.lab1765) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1765 FermatRank62Midwindow.lab1765 h 3000000000000001 42 51978778525735928302050001037812080621910538829337998865329814982697676024516424435228475392 25989389262868089994383773764910907892145846101143229300712442346143318678401504209555195849 [8673913027125286,9093385195596530,9579831911828519,10150684907388797,10829999971823339,11651933668160100,12666666625981274,13951048900284224,15629032192479946,17914285625508500,21209302197254030,26373134123535399,35624999613806435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n682 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab26) : False:=by
  exact _c.finish FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab26 h 3000000000000001 43 6497347315716991037756250129726510077738817353667249858166226872837209503064553054403559424 3248673657858513273506770510773606331767433164626940266697369170047490288288023280052083137 [7867974604118094,8184167621064005,8544289821364019,8958179342589625,9438849046942751,10003879484527669,10677615831038267,11494767785920602,12506582180376098,13792023394422648,15479442660308198,17792344097342082,21157621743737464,26505051797479741]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank62Midwindow.lab1765) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1604910353022967∈X
  · exact n681 _c _card _cover (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n682 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n676 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n677 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n680 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n684 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l4 FermatRank58Midwindow.lab51) : False:=by
  exact _c.finish FermatMiddleCardQuota.l4 FermatRank58Midwindow.lab51 h 1899534375366751 43 967438078805365116562939657794048960709128370620492722618695099741330996888596827085475680129220870144 483719039402687216528095279313803691706516564922062690054442573923135082863916512560136888172596873277 [4465181937915182,4613548361433937,4780127474633118,4968492111183470,5183215013233289,5430244944907471,5717466385613963,6055556599252748,6459342323917193,6950032438257831,7559066035447442,8335126488472604,9357843387789280,10767027668982184]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n686 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatMiddleCardQuota.l11 FermatMiddleCardQuota.l11) : False:=by
  exact _c.finish FermatMiddleCardQuota.l11 FermatMiddleCardQuota.l11 h 3000000000000001 43 25380262952019496241235352069244179991167255287762694758461823722020349621345910368763904 12690131476009874050507019779708952636508604408192885493891577724062431539872479499605407 [4333170276826961,4379508615824779,4429184207493989,4482571038638926,4540101145223539,4602276329839511,4669682836842487,4743009894394754,4823073366772624,4910846239194095,5007498354326780,5114448850691908,5233436306426231,5366613978676799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n686
