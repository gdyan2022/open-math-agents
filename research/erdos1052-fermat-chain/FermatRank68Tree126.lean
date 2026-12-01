import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets19
import FermatRank62Sets08
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets16
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank68Extra0551
import FermatRank68Extra0552
import FermatRank68Extra0553
import FermatRank68Extra0554
import FermatRank68Extra0555
import FermatRank68Tree125

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4076 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab428 FermatRank60Midwindow.lab1567) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4077 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4078 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4074 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab428 FermatRank60Midwindow.lab1582) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4075 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4076 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4091 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1087 FermatRank60Midwindow.lab1087) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4092 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1339 FermatRank62Midwindow.lab1339) : False:=by
  exact _c.completeState row4092 (by simpa only [same4092] using h) (close4092)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4090 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1339 FermatRank60Midwindow.lab1087) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4091 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4092 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4094 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1574 FermatRank62Midwindow.lab1574) : False:=by
  exact _c.completeState row4094 (by simpa only [same4094] using h) (close4094)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4095 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab545 FermatRank60Midwindow.lab545) : False:=by
  exact _c.completeState row4095 (by simpa only [same4095] using h) (close4095)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4093 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab545 FermatRank62Midwindow.lab1574) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4094 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4095 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4089 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab545 FermatRank60Midwindow.lab1087) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4090 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4093 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4098 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1061 FermatRank60Midwindow.lab1061) : False:=by
  exact _c.completeState row4098 (by simpa only [same4098] using h) (close4098)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4099 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1097 FermatRank62Midwindow.lab1097) : False:=by
  exact _c.completeState row4099 (by simpa only [same4099] using h) (close4099)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4097 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1097 FermatRank60Midwindow.lab1061) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4098 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4099 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4101 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1546 FermatRank62Midwindow.lab1546) : False:=by
  exact _c.completeState row4101 (by simpa only [same4101] using h) (close4101)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4102 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab502 FermatRank60Midwindow.lab502) : False:=by
  exact _c.completeState row4102 (by simpa only [same4102] using h) (close4102)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4100 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab502 FermatRank62Midwindow.lab1546) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4101 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4102 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4096 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab502 FermatRank60Midwindow.lab1061) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4097 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4100 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4088 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab502 FermatRank60Midwindow.lab1087) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4089 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4096 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4106 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1387 FermatRank62Midwindow.lab1387) : False:=by
  exact _c.completeState row4106 (by simpa only [same4106] using h) (close4106)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4107 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab657 FermatRank62Midwindow.lab657) : False:=by
  exact _c.completeState row4107 (by simpa only [same4107] using h) (close4107)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4105 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab657 FermatRank62Midwindow.lab1387) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4106 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4107 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4110 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1423 FermatRank62Midwindow.lab1423) : False:=by
  exact _c.completeState row4110 (by simpa only [same4110] using h) (close4110)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4111 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab693 FermatRank62Midwindow.lab693) : False:=by
  exact _c.completeState row4111 (by simpa only [same4111] using h) (close4111)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4109 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab693 FermatRank62Midwindow.lab1423) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4110 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4111 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4114 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1817 FermatRank62Midwindow.lab1817) : False:=by
  exact _c.completeState row4114 (by simpa only [same4114] using h) (close4114)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4115 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1175 FermatRank62Midwindow.lab1175) : False:=by
  exact _c.completeState row4115 (by simpa only [same4115] using h) (close4115)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4113 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1175 FermatRank62Midwindow.lab1817) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887375299825517∈X
  · exact n4114 _c _card _cover (admitChoice h (req 2887375299825517 hp) (FermatRank60Midwindow.kill2887375299825517 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4115 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4117 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1813 FermatRank62Midwindow.lab1813) : False:=by
  exact _c.completeState row4117 (by simpa only [same4117] using h) (close4117)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4118 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab533 FermatRank60Midwindow.lab533) : False:=by
  exact _c.completeState row4118 (by simpa only [same4118] using h) (close4118)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4116 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab533 FermatRank62Midwindow.lab1813) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887375299825517∈X
  · exact n4117 _c _card _cover (admitChoice h (req 2887375299825517 hp) (FermatRank60Midwindow.kill2887375299825517 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4118 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4112 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab533 FermatRank62Midwindow.lab1817) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4113 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4116 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4108 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab533 FermatRank62Midwindow.lab1821) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4109 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4112 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4104 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab533 FermatRank60Midwindow.lab1315) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4105 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4108 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4104
