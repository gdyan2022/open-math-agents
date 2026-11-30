import BinaryChildSieveClash00
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets18
import BinaryChildSieveSets24
import BinaryChildSieveSets25
import BinaryChildSieveSets26
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25
import FermatRank60Context
import FermatRank60Tree000
import FermatRank60Tree068

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2213 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set779) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n2214 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2223 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set26 FermatRank56Midwindow.set675) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2224 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1018) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2222 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1022) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n2223 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2212 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1023) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact n2213 c (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2222 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n24 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1024) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact n25 c (admitChoice h (req 67108351 hp) (FermatRank56Midwindow.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2212 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n22 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set15 FermatRank56Midwindow.set1025) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n23 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n24 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2234 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set72 FermatRank56Midwindow.set497) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2236 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set83 FermatRank56Midwindow.set643) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2239 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set130 FermatRank56Midwindow.set632) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2241 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set146 FermatRank56Midwindow.set622) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2243 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set168 FermatRank56Midwindow.set625) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2246 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set232 FermatRank56Midwindow.set621) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2248 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set246 FermatRank56Midwindow.set513) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2250 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set268 FermatRank56Midwindow.set411) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2252 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set307 FermatRank56Midwindow.set509) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2257 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s293 FermatWindowSuccessorSieve.s742) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s293 FermatWindowSuccessorSieve.s742 h 57309598529102 32 328616644148877812690955690196383868956803381932671297661538512067907802191482189558195667985705730048 164308322074441773375195231843682772818643661281324674483745809095200741205466815690425862025050325663 [1833907152931293,1187631441153042165244022269316]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2259 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s334 FermatWindowSuccessorSieve.s740) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s334 FermatWindowSuccessorSieve.s740 h 51791489393023 32 8115458807371316259720808116888421464196279922814030216900966663250927131147658452463837974137423225056919552 4057729403685978483579803307604157420096429565659578983563885233331341423907453989930523925819060428065737391 [405324905112544,519778246013925]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2260 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s251 FermatWindowSuccessorSieve.s997) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s251 FermatWindowSuccessorSieve.s997 h 36333586956817 33 164308322074438906345477845098191934478401690966335648830769256033953901095741094779097833992852865024 82154161037236643814236890031715299795168075466028857561205973894895233094144350189949127046676350791 [157707163781488,176089436319473,201033582134064]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2258 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s251 FermatWindowSuccessorSieve.s999) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n2259 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2260 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2256 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s251 FermatWindowSuccessorSieve.s1001) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n2257 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2258 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2262 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s279 FermatWindowSuccessorSieve.s723) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s279 FermatWindowSuccessorSieve.s723 h 10427556104353 33 68968770377182591623651611463016024807221032040062625438986258460257792895323282021023744 34484385188599134980059617823717585733257235778768244382849146486240576765814552624445343 [145166512221971,243484121423381,872608693987485]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2263 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s206 FermatWindowSuccessorSieve.s994) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s206 FermatWindowSuccessorSieve.s994 h 7674622441183 34 34484385188591295811825805731508012403610516020031312719493129230128896447661641010511872 17242192594302874533870522486739257207913166417852871733114963452563792616326765960852551 [81121451338612,114256005050953,201860252903634,1098280408961233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2261 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s206 FermatWindowSuccessorSieve.s996) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n2262 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2263 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2255 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s206 FermatWindowSuccessorSieve.s1001) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2256 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2261 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2266 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s288 FermatWindowSuccessorSieve.s741) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s288 FermatWindowSuccessorSieve.s741 h 10427556104353 33 74717634091333178650777637689407567729654156615449200394516612438159870410420025804455936 37358817045675735484455840664405076365573527134432830063899552573930417568522597529025889 [134793299949542,214881133127675,584687289801285]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2267 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s238 FermatWindowSuccessorSieve.s998) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s238 FermatWindowSuccessorSieve.s998 h 7674622441183 34 37358817045666589325388818844703783864827078307724600197258306219079935205210012902227968 18679408522841450443358636536621838069039379688037062828520377554101570835141294514239673 [77871134097841,107730753630679,181797888006722,678039101210071]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2265 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s238 FermatWindowSuccessorSieve.s1000) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n2266 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2267 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2268 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s185 FermatWindowSuccessorSieve.s995) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2264 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s185 FermatWindowSuccessorSieve.s1000) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n2265 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2268 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2254 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s185 FermatWindowSuccessorSieve.s1001) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n2255 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2264 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2269 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set185 FermatWindowSuccessorSieve.s1051) : False:=by
  exact c.finish FermatRank56Midwindow.set185 FermatWindowSuccessorSieve.s1051 h 4398113619967 36 3920360882905316905879724182010140378235517822324743154330095818671235530752 1960180441455176376718225410108142547348107366893291326610384545500158582991 [28025668012180,33107366854134,40973910326238,54778501864550,85320613102339,209905221936348]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2269
