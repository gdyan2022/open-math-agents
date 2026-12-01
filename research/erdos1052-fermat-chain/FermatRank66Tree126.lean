import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets20
import BinaryChildSieveSets31
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets18
import FermatRank60Sets19
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets22
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets03
import FermatRank66Extra607
import FermatRank66Extra608
import FermatRank66Tree124
import FermatRank66Tree125

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4093 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab661 FermatRank62Midwindow.lab661) : False:=by
  exact _c.completeState row4093 (by simpa only [same4093] using h) (close4093)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4091 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab661 FermatRank62Midwindow.lab1390) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4092 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4093 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4096 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1835 FermatRank62Midwindow.lab1835) : False:=by
  exact _c.completeState row4096 (by simpa only [same4096] using h) (close4096)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4097 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab705 FermatRank62Midwindow.lab705) : False:=by
  exact _c.completeState row4097 (by simpa only [same4097] using h) (close4097)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4095 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab705 FermatRank62Midwindow.lab1835) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887385612654527∈X
  · exact n4096 _c _card _cover (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4097 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4098 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1826) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1826 h 2887385612654527 39 4254967515530667192933352458277517136945072484417234750357428973370657880704364858074523256127674643042565319819264 2127483757765340889070103269381634516522496175872987635714738506659305242678215734364168644742958632240811883902423 [11377537169400563,12331765522174793,13527650198824065,15070298768636612,17136109583517764,20045556091505000,24448021711257083,31889394823333989,47174524914225721,96525013437626510]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4094 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1835) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4095 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4098 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4090 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1862) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4091 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4094 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4086 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1881) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4087 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4090 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4074 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank62Midwindow.lab1885) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4075 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4086 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4058 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank60Midwindow.lab1503) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4059 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4074 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4056 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank60Midwindow.lab1508) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4057 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4058 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4054 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank60Midwindow.lab1513) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4055 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4056 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4052 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank60Midwindow.lab1518) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4053 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4054 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4050 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatRank60Midwindow.lab1525) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n4051 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4052 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4048 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatWindowSuccessorSieve.s1257) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n4049 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4050 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4046 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatWindowSuccessorSieve.s1260) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n4047 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4048 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4044 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatWindowSuccessorSieve.s1263) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n4045 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4046 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4042 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s413 FermatWindowSuccessorSieve.s1267) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:61299643920583∈X
  · exact n4043 _c _card _cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4044 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4101 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s460 FermatWindowSuccessorSieve.s807) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4103 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s506 FermatWindowSuccessorSieve.s802) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4105 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab61 FermatRank60Midwindow.lab681) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4107 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab100 FermatRank60Midwindow.lab694) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4109 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab163 FermatRank60Midwindow.lab822) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4112 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab628 FermatRank60Midwindow.lab628) : False:=by
  exact _c.completeState row4112 (by simpa only [same4112] using h) (close4112)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4113 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab294 FermatRank60Midwindow.lab294) : False:=by
  exact _c.completeState row4113 (by simpa only [same4113] using h) (close4113)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4111 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab294 FermatRank60Midwindow.lab628) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4112 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4113 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4116 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab671 FermatRank60Midwindow.lab671) : False:=by
  exact _c.completeState row4116 (by simpa only [same4116] using h) (close4116)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4117 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab417 FermatRank60Midwindow.lab417) : False:=by
  exact _c.finish FermatRank60Midwindow.lab417 FermatRank60Midwindow.lab417 h 3000000000000001 38 4357020253050420868819538751950982983672066845093585701478716638900027485339845361656811923956074953937349318077841408 2178510126525216686510417311358193991971486726466636546542553928613287044088326249827449829347989001179385182543078081 [13240891257132209,14586660678910677,16339641012493802,18717604046758125,22127290181000056,27426160110044356,36785945460133791,57775015650873378,147615435596567432]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4115 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab417 FermatRank60Midwindow.lab671) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4116 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4117 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4120 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab781 FermatRank60Midwindow.lab781) : False:=by
  exact _c.finish FermatRank60Midwindow.lab781 FermatRank60Midwindow.lab781 h 3000000000000001 37 5068351236890052809859176851207255092597217276310239426406429110136470503385849534378325876825446668477012802630400178405769216 2534175618445037545193529565845749756295079942248870746283235719460748895701229291677845392608706154793091290672186345788987327 [8416721397075740,8861150893828687,9385027688344365,10011746079797082,10774885049559862,11724427509545409,12938170885890128,14544201557904379]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4121 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab242 FermatRank64Midwindow.lab242) : False:=by
  exact _c.finish FermatRank64Midwindow.lab242 FermatRank64Midwindow.lab242 h 3000000000000001 38 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698034093064090603920995961412823593310408559928968674743370597001740945192402424707777611392897690177 [7285500360413768,7578075544908805,7913526683653404,8302023982374621,8757230306949357,9297941312146595,9950745601861425,10754530616747923,11768523698211284]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n4121
