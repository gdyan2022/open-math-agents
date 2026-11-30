import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Clash00
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set347 FermatRank56Midwindow.set733) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set351 FermatRank56Midwindow.set519) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n300 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set377 FermatRank56Midwindow.set724) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n302 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set381 FermatRank56Midwindow.set700) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n304 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set385 FermatRank56Midwindow.set517) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set389 FermatRank56Midwindow.set689) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set391 FermatRank56Midwindow.set694) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set394 FermatRank56Midwindow.set696) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set397 FermatRank56Midwindow.set446) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n315 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab44 FermatRank56Midwindow.set703) : False:=by
  exact c.finish lab44 FermatRank56Midwindow.set703 h 4852984899215192 32 31701010966294204139534406706595396344516718448492305534769401028323934106045540829936867086474309472878592 15850505483147105335902543216068187616552006105459249667494364812090774289133159906209413162141195597758787 [155295516774886155,1166706563708583829277290056088182]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n317 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab49 lab49) : False:=by
  exact c.finish lab49 lab49 h 3000000000000001 32 831660456411774852832800016604993289950568621269407981845277039723162816392262790963655606272 415830228205887634099627114971886534516349096164823325397292871125936653214471122948002222817 [64071458672750404,186624424695541523]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n318 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set399 lab55) : False:=by
  exact c.finish FermatRank56Midwindow.set399 lab55 h 2325376196328721 33 25989389262867964151025000518906040310955269414668999432664907491348838012258212217614237696 12994694631433995406602802416591213539712966252441766047222641410733076875807280587699304637 [32167280628796924,53704862669866925,186959552576668640]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n316 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set399 lab61) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n317 c (admitChoice h (req 1899534375366751 hp) (kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n318 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n314 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set399 FermatRank56Midwindow.set703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n315 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n316 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n320 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab34 FermatRank56Midwindow.set691) : False:=by
  exact c.finish lab34 FermatRank56Midwindow.set691 h 1899534375366751 33 61916037043543367460028138098819133485384215719711534247596486383445183800870196933470443528270135689216 30958018521771727468655110485726959875036504883364060042523840041375602903415269267005172194107671816899 [23357255435774247,36101391588295499,86123641855939999]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n321 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set369 lab59) : False:=by
  exact c.finish FermatRank56Midwindow.set369 lab59 h 1899534375366751 34 50760525904038992482470704138488359982334510575525389516923647444040699242691820737527808 25380262952019552906876180328133675033558943481447124011212179274357845353416491215212349 [15228433452010414,19340990002945168,27123792388918582,47449132841834375]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n321
