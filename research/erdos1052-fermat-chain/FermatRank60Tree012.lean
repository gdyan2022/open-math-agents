import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Case459
import FermatRank60Case461
import FermatRank60Case463
import FermatRank60Case464
import FermatRank60Clash03
import FermatRank60Context
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Tree011

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n430 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab34 FermatRank56Midwindow.set691) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n431 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n432 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1195 lab1195) : False:=by
  exact c.finish lab1195 lab1195 h 3000000000000001 35 1624336828929247759439062532431627519434704338416812464541556718209302375766138263600889856 812168414464625265458196828392276670141653421016805098277641323921712156177548214141754209 [20513171215244876,24765321341218580,31744377724576412,45311606055467727,83134994724232216,758453677015243846]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1231 lab1231) : False:=by
  exact c.finish lab1231 lab1231 h 3000000000000001 35 101521051808077984964941408276976719964669021151050779033847294888081398485383641475055616 50760525904039083984800131688215688140874973854639636717752995792169333286263120790847589 [19416100308660116,23140359794608998,29050292566636380,39869045757679826,66056622509166131,220651476521362647]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set369) : False:=by
  exact c.finish FermatRank56Midwindow.set369 FermatRank56Midwindow.set369 h 3000000000000001 36 50760525904038992482470704138488359982334510575525389516923647444040699242691820737527808 25380262952019552906876180328133675033558943481447124011212179274357845353416491215212349 [16124223655069850,18427528464370449,21711380881533666,26771250158136858,35581953457701473,54770418127463401,128940401386206154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 lab1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n438 c (admitChoice h (req 2325376196328721 hp) (kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n439 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n435 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank58Midwindow.lab59) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n436 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n437 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n429 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set691) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n430 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n435 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n417 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n418 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n429 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n415 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n416 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n417 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n413 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set707) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n414 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n415 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n411 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set709) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n412 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n413 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n409 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set712) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n410 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n411 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n407 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set715) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n408 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n409 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n405 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set720) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n406 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n407 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set724) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n404 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n405 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set382 FermatRank56Midwindow.set701) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n444 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set386 FermatRank56Midwindow.set518) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set390 FermatRank56Midwindow.set690) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set392 FermatRank56Midwindow.set695) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set395 FermatRank56Midwindow.set697) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n452 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set398 FermatRank56Midwindow.set447) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n456 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1216 lab1216) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n458 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1238 lab1238) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab45 FermatRank58Midwindow.lab45) : False:=by
  exact c.completeState row459 (by simpa only [row459_eq] using h) (close459)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n457 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab45 lab1238) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n458 c (admitChoice h (req 2325376196328721 hp) (kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n459 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n455 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab45 FermatRank56Midwindow.set704) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n456 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n457 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n461 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab50 FermatRank58Midwindow.lab50) : False:=by
  exact c.completeState row461 (by simpa only [row461_eq] using h) (close461)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab56 FermatRank58Midwindow.lab56) : False:=by
  exact c.completeState row463 (by simpa only [row463_eq] using h) (close463)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n464 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set400 FermatRank56Midwindow.set400) : False:=by
  exact c.completeState row464 (by simpa only [row464_eq] using h) (close464)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n462 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set400 FermatRank58Midwindow.lab56) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n463 c (admitChoice h (req 2325376196328721 hp) (kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n464 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n460 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set400 FermatRank58Midwindow.lab62) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n461 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n462 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n454 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set400 FermatRank56Midwindow.set704) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n455 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n460 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n454
