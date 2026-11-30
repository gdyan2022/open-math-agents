import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets10
import BinaryRank56Sets12
import FermatRank58Context
import FermatRank58Tree049
import FermatRank58Tree050

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n836 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra18 FermatNineWindowBoxes.extra164) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n837 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n838 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n843 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra46 FermatNineWindowBoxes.extra170) : False:=by
  exact c.finish FermatNineWindowBoxes.extra46 FermatNineWindowBoxes.extra170 h 34360131583 32 67351287122384086301077301884935617859562476930039642157790569318957211121972169146368 33675643562738231952953291574131535139612348298306611291165406188533133654269246092743 [696952786312,1844067978597]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n844 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra24 FermatNineWindowBoxes.extra168) : False:=by
  exact c.finish FermatNineWindowBoxes.extra24 FermatNineWindowBoxes.extra168 h 34360131583 33 3920301063858321997401980621514816970994139127574871711585473237597663789056 1960150532133253695526497041085833554153037371499867539468047175104875940409 [316939158365,426567516147,675176276847]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n842 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra24 FermatNineWindowBoxes.extra170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n843 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n844 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n845 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set141 FermatNineWindowBoxes.extra169) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n841 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set141 FermatNineWindowBoxes.extra170) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n842 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n845 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n835 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set141 FermatRank56Midwindow.set416) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n836 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n841 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n846 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set490) : False:=by
  exact c.finish FermatRank56Midwindow.set89 FermatRank56Midwindow.set490 h 12644257663 35 14954761748727119435890123830851810344673687467860686155645268392935424 7477380877060130274229899908097789141710781137199669886268170694384389 [97052283719,120763048166,162998547864,259385484550,700071000338]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n834 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set492) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n835 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n846 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n818 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n819 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n834 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n802 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set89 FermatRank56Midwindow.set496) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n803 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n818 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n851 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra140) : False:=by
  exact c.finish FermatNineWindowBoxes.extra19 FermatNineWindowBoxes.extra140 h 615028397641 32 1003612386023761127905209390594595936828292562515134247508504529579836295872512 501806193012696471307349353131365302491633620418267061838942682177776084030119 [19680908724534,41008473288196521913469532]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n853 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra159) : False:=by
  exact c.finish FermatNineWindowBoxes.extra27 FermatNineWindowBoxes.extra159 h 48529335768 32 62725774126485070494075586912162246051768285157195890469281533098739768492032 31362887063888801810696656454770430503839196374635820041394512589589957488859 [1552938744598,248363806278695423765339]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n855 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra158) : False:=by
  exact c.finish FermatNineWindowBoxes.extra37 FermatNineWindowBoxes.extra158 h 44431702055 32 134704629642934749264944553638703173451603578203247315310520036055191001748678285197312 67352314822983236319235901759919249727376796587172048108804388155591937123168341763513 [1421814465762,66087398710849875458207]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n856 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra156) : False:=by
  exact c.finish FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra156 h 34360131583 33 7840721765810633811759448364020280756471035644649486308660191637342471061504 3920360883221741877621672836931932128493955638036086830246171851954664462919 [408854928339,620038144268,1377396352436]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n854 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra12 FermatNineWindowBoxes.extra158) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n855 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n856 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n854
