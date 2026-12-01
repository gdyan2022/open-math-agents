import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Sets02
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank68Extra0741
import FermatRank68Tree208

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6728 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab160 FermatRank64Midwindow.lab366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6729 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6730 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab160 FermatRank64Midwindow.lab543) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n6725 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6728 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab160 FermatRank64Midwindow.lab556) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6719 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6724 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab160 FermatRank62Midwindow.lab1165) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n6711 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6718 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6735 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab84 FermatRank64Midwindow.lab562) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6737 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab209 FermatRank66Midwindow.lab209) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6738 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab173 FermatRank64Midwindow.lab173) : False:=by
  exact _c.completeState row6738 (by simpa only [same6738] using h) (close6738)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6736 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab173 FermatRank66Midwindow.lab209) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6737 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6738 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6734 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab173 FermatRank64Midwindow.lab562) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n6735 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6736 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6741 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab551 FermatRank64Midwindow.lab551) : False:=by
  exact _c.completeState row6741 (by simpa only [same6741] using h) (close6741)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6742 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab233 FermatRank64Midwindow.lab233) : False:=by
  exact _c.completeState row6742 (by simpa only [same6742] using h) (close6742)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6740 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab233 FermatRank64Midwindow.lab551) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6741 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6742 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6744 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab447 FermatRank64Midwindow.lab447) : False:=by
  exact _c.completeState row6744 (by simpa only [same6744] using h) (close6744)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6745 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab130 FermatRank64Midwindow.lab130) : False:=by
  exact _c.finish FermatRank64Midwindow.lab130 FermatRank64Midwindow.lab130 h 3000000000000001 36 45247956368828806152187897885936651226220900563618754816751552416000738520726783737469317952838227542091440160615972420747582672055376362261801879994368 22623978184414449643194287005875463288862071248001884843173910780217327307392018981241689241390440255507612708977502457408415325527851937589674240509197 [17490099420538670,20290160826596825,24431594068740458,31181868233166478,44139513613790408,79154189482767227,514514989540157359]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6743 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab130 FermatRank64Midwindow.lab447) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6744 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6745 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6739 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab130 FermatRank64Midwindow.lab551) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n6740 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6743 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6733 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab130 FermatRank64Midwindow.lab562) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6734 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6739 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6749 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab557 FermatRank64Midwindow.lab557) : False:=by
  exact _c.completeState row6749 (by simpa only [same6749] using h) (close6749)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6750 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab236 FermatRank64Midwindow.lab236) : False:=by
  exact _c.completeState row6750 (by simpa only [same6750] using h) (close6750)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6748 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab236 FermatRank64Midwindow.lab557) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6749 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6750 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6752 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab485 FermatRank64Midwindow.lab485) : False:=by
  exact _c.completeState row6752 (by simpa only [same6752] using h) (close6752)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6753 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab165 FermatRank64Midwindow.lab165) : False:=by
  exact _c.finish FermatRank64Midwindow.lab165 FermatRank64Midwindow.lab165 h 3000000000000001 36 723967301901260898435006366174986419619534409017900077068024838656011816331628539799509087245411640673463042569855558731961322752886021796188830079909888 361983650950631243766925607148711825918735555824249432308815978381559251198109672211487417071837821125244720892657469151634385022130619449547971043048859 [16401008000818473,18800488984653090,22246644486106158,27615362261978118,37137889343631779,58676518229542757,153856379605526562]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6751 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab165 FermatRank64Midwindow.lab485) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6752 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6753 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6747 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab165 FermatRank64Midwindow.lab557) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n6748 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6751 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6756 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab546 FermatRank64Midwindow.lab546) : False:=by
  exact _c.finish FermatRank64Midwindow.lab546 FermatRank64Midwindow.lab546 h 3000000000000001 35 85188220470394392425454006535223069179813962363336019235883742015070239707514184271149563071956208621504289773116868361271569718963580195970335320950347879222509663948898304 42594110235197273224174664993270991137882323513339834402411290127074520579256056025409281534845408948222047213657935210651050077080309014199845203149781360114378800160892147 [19358081213850786,23055582030375027,28912780405643790,39602468681255979,65304801491066837,212218451234434092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab78 FermatRank66Midwindow.lab78) : False:=by
  exact _c.finish FermatRank66Midwindow.lab78 FermatRank66Midwindow.lab78 h 3000000000000001 36 69839722927767205179034346320066475864508471590039348253353036887020563898618062704162780097708322990715174882068986655727265630908080806011106321950627069952 34919861463883694353983822531597222334561131118380789833443701512565002987176050177646666959373560468076239183063854525997933177275698604845392161091892425997 [13699365981204906,15253698376405612,17336393881932736,20272028005963710,24719482025015645,32251615078516246,47781440787571218]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab78 FermatRank64Midwindow.lab546) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6756 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6757 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6759 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab173 FermatRank66Midwindow.lab173) : False:=by
  exact _c.finish FermatRank66Midwindow.lab173 FermatRank66Midwindow.lab173 h 3000000000000001 36 6898998022531614448293282826701637425000596243586447590158056035309470921684102079051872338574830191655422372067185801232756576088619695052113695088720091236681121792 3449499011265817623749537692200653595963808860442660393571344436710759853066862896613277105759545941982522970582933190014769330102655449036204302176743262585571609627 [11941029445461210,13052483120892493,14479491382910270,16378671348674144,19030829873340278,22994494747808358,29562025441391436]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab67 FermatRank64Midwindow.lab67) : False:=by
  exact _c.finish FermatRank64Midwindow.lab67 FermatRank64Midwindow.lab67 h 3000000000000001 37 5655994546103600769023487235742081403277612570452344352093944052000092315090847967183664744104778442761430020076996552593447834006922045282725234999296 2827997273051811228874094705999137674589546374539602743365564343207328675460902912990534314349147502699209250416433174537729012087657350723360200277477 [9648875214172256,10281864412779763,11048059368450192,11994452142306217,13193084097057805,14760302942832153,16897012463222552,19982541696607141]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6758 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab67 FermatRank66Midwindow.lab173) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6759 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6760 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6754 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab67 FermatRank64Midwindow.lab546) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n6755 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6758 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6746 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab67 FermatRank64Midwindow.lab557) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6747 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6754 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n6746
