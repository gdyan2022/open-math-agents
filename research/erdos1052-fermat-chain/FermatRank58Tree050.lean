import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets03
import BinaryRank56Sets12
import FermatRank58Context
import FermatRank58Tree049

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n827 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra54 FermatNineWindowBoxes.extra144) : False:=by
  exact c.finish FermatNineWindowBoxes.extra54 FermatNineWindowBoxes.extra144 h 50987923582 32 1077620593958145380817236830158969885752999630880634274524649109103315377951554706341888 538810296989640100476106931610910295445956027435516000379701820816563187049842158215351 [1631613554650,504162068033613197566315]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra17 FermatNineWindowBoxes.extra188) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n826 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra17 FermatNineWindowBoxes.extra193) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n827 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n828 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n824 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra17 FermatNineWindowBoxes.extra194) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n825 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n826 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n822 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra17 FermatNineWindowBoxes.extra195) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n823 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n824 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n831 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra45 FermatNineWindowBoxes.extra198) : False:=by
  exact c.finish FermatNineWindowBoxes.extra45 FermatNineWindowBoxes.extra198 h 105381145247 32 8828002608279371727827406267266051175324292101128016056190241082912997490601380098691039232 4414001304181571927059284584242617109314017045234609438781319319466560878623917859752047873 [3372196647913,483126549403606529740289]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n832 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra22 FermatNineWindowBoxes.extra196) : False:=by
  exact c.finish FermatNineWindowBoxes.extra22 FermatNineWindowBoxes.extra196 h 34360131583 33 513849541644165697487467207984433119656085792007748734724354319144876183486726144 256924770839475663052321473342286815297638210262012244441169592199506757508729599 [487472428974,829173668767,3266891943365]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n830 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra22 FermatNineWindowBoxes.extra198) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n831 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n832 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n833 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set124 FermatNineWindowBoxes.extra197) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n829 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set124 FermatNineWindowBoxes.extra198) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n830 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n833 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n821 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set124 FermatRank56Midwindow.set491) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n822 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n829 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n819 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set124 FermatRank56Midwindow.set494) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n820 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n821 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n837 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra30 FermatNineWindowBoxes.extra164) : False:=by
  exact c.finish FermatNineWindowBoxes.extra30 FermatNineWindowBoxes.extra164 h 39946238758 32 501798536173865215667453519553896572287249808329583579082940574412500964999168 250899268093213531292077070093304943346952087008024607765829829264349472219609 [1278279640282,295351410198533375831031]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n839 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra41 FermatNineWindowBoxes.extra163) : False:=by
  exact c.finish FermatNineWindowBoxes.extra41 FermatNineWindowBoxes.extra163 h 37127785861 32 1077620593958145380817236830158969885752999630880634274524649109103315377951554706341888 538810296993585010076639916409329126816007338627323493727565296723020092731817126253763 [1188089147580,385612438986562848414366]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n840 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra18 FermatNineWindowBoxes.extra161) : False:=by
  exact c.finish FermatNineWindowBoxes.extra18 FermatNineWindowBoxes.extra161 h 34360131583 33 62724817021733151958431689944237071535906226041197947385367571801562620624896 31362408513536795857383606157886101868911944122726291528048765579905866148669 [387593354917,571048404499,1150970850060]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n838 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra18 FermatNineWindowBoxes.extra163) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n839 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n840 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n838
