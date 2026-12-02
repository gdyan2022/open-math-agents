import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank62Sets06
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank70Links0268

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab713 FermatRank60Midwindow.lab933) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4154 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab921 FermatRank60Midwindow.lab921) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4155 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab466) : False:=by
  exact _c.completeState row4155 (by simpa only [same4155] using h) (close4155)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4153 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab921) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4154 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4155 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4151 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab466 FermatRank60Midwindow.lab933) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4152 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4153 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab928 FermatRank60Midwindow.lab928) : False:=by
  exact _c.completeState row4158 (by simpa only [same4158] using h) (close4158)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4159 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab370 FermatRank64Midwindow.lab370) : False:=by
  exact _c.completeState row4159 (by simpa only [same4159] using h) (close4159)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4157 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab370 FermatRank60Midwindow.lab928) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4158 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4159 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4161 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab677 FermatRank64Midwindow.lab677) : False:=by
  exact _c.completeState row4161 (by simpa only [same4161] using h) (close4161)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4162 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab381) : False:=by
  exact _c.completeState row4162 (by simpa only [same4162] using h) (close4162)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4160 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank64Midwindow.lab677) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4161 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4162 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab928) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4157 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4160 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab381 FermatRank60Midwindow.lab933) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4151 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4156 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4168 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1762 FermatRank62Midwindow.lab1762) : False:=by
  exact _c.completeState row4168 (by simpa only [same4168] using h) (close4168)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4169 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab685 FermatRank64Midwindow.lab685) : False:=by
  exact _c.completeState row4169 (by simpa only [same4169] using h) (close4169)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4167 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab685 FermatRank62Midwindow.lab1762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4168 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4169 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4171 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab744 FermatRank64Midwindow.lab744) : False:=by
  exact _c.completeState row4171 (by simpa only [same4171] using h) (close4171)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4172 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab507 FermatRank64Midwindow.lab507) : False:=by
  exact _c.completeState row4172 (by simpa only [same4172] using h) (close4172)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4170 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab507 FermatRank64Midwindow.lab744) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4171 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4172 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4166 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab507 FermatRank62Midwindow.lab1762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4167 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4170 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4175 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab786 FermatRank64Midwindow.lab786) : False:=by
  exact _c.completeState row4175 (by simpa only [same4175] using h) (close4175)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4176 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab681 FermatRank64Midwindow.lab681) : False:=by
  exact _c.completeState row4176 (by simpa only [same4176] using h) (close4176)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4174 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab681 FermatRank64Midwindow.lab786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4175 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4176 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4178 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab715 FermatRank64Midwindow.lab715) : False:=by
  exact _c.completeState row4178 (by simpa only [same4178] using h) (close4178)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4179 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab550 FermatRank62Midwindow.lab550) : False:=by
  exact _c.completeState row4179 (by simpa only [same4179] using h) (close4179)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4177 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab550 FermatRank64Midwindow.lab715) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n4178 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4179 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4173 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab550 FermatRank64Midwindow.lab786) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4174 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4177 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4165 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab550 FermatRank62Midwindow.lab1762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4166 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4173 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4183 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1480 FermatRank62Midwindow.lab1480) : False:=by
  exact _c.completeState row4183 (by simpa only [same4183] using h) (close4183)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4184 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab646 FermatRank64Midwindow.lab646) : False:=by
  exact _c.completeState row4184 (by simpa only [same4184] using h) (close4184)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4182 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab646 FermatRank62Midwindow.lab1480) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4183 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4184 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4186 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab682 FermatRank64Midwindow.lab682) : False:=by
  exact _c.completeState row4186 (by simpa only [same4186] using h) (close4186)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n4186
