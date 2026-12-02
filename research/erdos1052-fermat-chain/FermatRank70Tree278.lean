import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets02
import BinaryChildSieveSets27
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets15
import FermatRank62Clash00
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets22
import FermatRank64Clash00
import FermatRank64NineGate
import FermatRank70Links0429
import FermatRank70Tree277

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8942 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1436 FermatRank62Midwindow.lab1436) : False:=by
  exact _c.completeState row8942 (by simpa only [same8942] using h) (close8942)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8940 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1436 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8941 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8942 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8944 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1771 FermatRank62Midwindow.lab1771) : False:=by
  exact _c.completeState row8944 (by simpa only [same8944] using h) (close8944)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8945 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1389 FermatRank62Midwindow.lab1389) : False:=by
  exact _c.completeState row8945 (by simpa only [same8945] using h) (close8945)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8943 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1389 FermatRank62Midwindow.lab1771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8944 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8945 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8939 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1389 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n8940 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8943 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8948 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1775 FermatRank62Midwindow.lab1775) : False:=by
  exact _c.completeState row8948 (by simpa only [same8948] using h) (close8948)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8949 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1433 FermatRank62Midwindow.lab1433) : False:=by
  exact _c.completeState row8949 (by simpa only [same8949] using h) (close8949)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8947 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1433 FermatRank62Midwindow.lab1775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8948 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8949 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8951 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1770 FermatRank62Midwindow.lab1770) : False:=by
  exact _c.completeState row8951 (by simpa only [same8951] using h) (close8951)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8952 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab660) : False:=by
  exact _c.completeState row8952 (by simpa only [same8952] using h) (close8952)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8950 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab1770) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n8951 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8952 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8946 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab1775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n8947 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8950 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8938 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8939 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8946 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8955 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1434 FermatRank62Midwindow.lab1434) : False:=by
  exact _c.completeState row8955 (by simpa only [same8955] using h) (close8955)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8956 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab697 FermatRank62Midwindow.lab697) : False:=by
  exact _c.completeState row8956 (by simpa only [same8956] using h) (close8956)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8954 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab697 FermatRank62Midwindow.lab1434) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n8955 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8956 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8958 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1432 FermatRank62Midwindow.lab1432) : False:=by
  exact _c.completeState row8958 (by simpa only [same8958] using h) (close8958)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8959 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s104) : False:=by
  exact _c.completeState row8959 (by simpa only [same8959] using h) (close8959)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8957 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank62Midwindow.lab1432) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n8958 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8959 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8953 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank62Midwindow.lab1434) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8954 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8957 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8937 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n8938 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8953 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8931 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1228) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245193896886271∈X
  · exact n8932 _c _card _cover (admitChoice h (req 245193896886271 hp) (FermatRank60Midwindow.kill245193896886271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8937 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8929 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1229) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n8930 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8931 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8927 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1230) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:83420448834847∈X
  · exact n8928 _c _card _cover (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8929 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8925 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1112) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8926 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8927 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8923 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1113) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791682765247∈X
  · exact n8924 _c _card _cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8925 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8921 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1114) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:35184094183423∈X
  · exact n8922 _c _card _cover (admitChoice h (req 35184094183423 hp) (FermatWindowSuccessorSieve.kill35184094183423 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8923 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8919 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1115) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:25895446249471∈X
  · exact n8920 _c _card _cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8921 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8917 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1116) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n8918 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8919 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8915 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1118) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6473861562367∈X
  · exact n8916 _c _card _cover (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8917 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8913 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1119) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8914 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8915 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8913
