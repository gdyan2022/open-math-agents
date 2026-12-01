import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets02
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets14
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
import FermatRank66Extra716
import FermatRank66Tree217

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7022 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1775 FermatRank62Midwindow.lab1775) : False:=by
  exact _c.completeState row7022 (by simpa only [same7022] using h) (close7022)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7023 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1433 FermatRank62Midwindow.lab1433) : False:=by
  exact _c.completeState row7023 (by simpa only [same7023] using h) (close7023)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7021 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1433 FermatRank62Midwindow.lab1775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n7022 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7023 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7025 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1770 FermatRank62Midwindow.lab1770) : False:=by
  exact _c.completeState row7025 (by simpa only [same7025] using h) (close7025)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7026 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab660) : False:=by
  exact _c.finish FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab660 h 3000000000000001 39 17656005216558743455654812534532102350648584202256032112380482165825994981202760197382078464 8828002608279399440363364231867861123650763952321448919739663743048666544377093738470577211 [12423695263585099,13543232987802496,14964635099829016,16829014941126710,19381676831474845,23090046191621619,28968646699775774,39710643192290965,65609024979608127,215575102520766062]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7024 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab1770) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1961551175090173∈X
  · exact n7025 _c _card _cover (admitChoice h (req 1961551175090173 hp) (FermatRank64Midwindow.kill1961551175090173 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7026 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7020 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank62Midwindow.lab1775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n7021 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7024 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7012 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab660 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7013 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7020 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7029 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1434 FermatRank62Midwindow.lab1434) : False:=by
  exact _c.completeState row7029 (by simpa only [same7029] using h) (close7029)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7030 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab697 FermatRank62Midwindow.lab697) : False:=by
  exact _c.finish FermatRank62Midwindow.lab697 FermatRank62Midwindow.lab697 h 3000000000000001 39 2567317532413107911648091329659248976225026421348994512980769625530529704620954605923403656138326016 1283658766206558241877828596141124110523593362691650282775273969667987011159874675556358747023630883 [11680369500127217,12643057298004009,13845912501569644,15391617467393539,17451118245233380,20331659586467427,24646445475298829,31821730390073715,46112507306041915,88512424510141332]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7028 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab697 FermatRank62Midwindow.lab1434) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n7029 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7030 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7032 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1432 FermatRank62Midwindow.lab1432) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1432 FermatRank62Midwindow.lab1432 h 3000000000000001 39 16838078705366843658118069204837896681450447275405914413815004506898875218584785649664 8419039352683450534132775815395615791197353923450185693708672972315315166987498810707 [11438484280332664,12352865521757331,13489490677266052,14940594642192832,16857645193395126,19507985842890759,23411849233890281,29733992744550105,41729710899636788,73252443995692265]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7033 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s104) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s104 h 3000000000000001 40 2104759838170855457264758650604737085181305909425739301726875563362359402323098206208 1052379919085432105231967371349396565187177942637718645074186677028113673316426733533 [9618242637136215,10194930896466573,10881713124220423,11713442817795405,12741420996201508,14044395986085519,15749754026827997,18077926979373085,21446323916806282,26752646268405747,36344669311798233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7031 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank62Midwindow.lab1432) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334719264282951∈X
  · exact n7032 _c _card _cover (admitChoice h (req 1334719264282951 hp) (FermatRank60Midwindow.kill1334719264282951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7033 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7027 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank62Midwindow.lab1434) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7028 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7031 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7011 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1227) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n7012 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7027 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7005 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1228) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245193896886271∈X
  · exact n7006 _c _card _cover (admitChoice h (req 245193896886271 hp) (FermatRank60Midwindow.kill245193896886271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7011 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7003 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1229) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n7004 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7005 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7001 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank60Midwindow.lab1230) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:83420448834847∈X
  · exact n7002 _c _card _cover (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7003 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6999 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1112) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n7000 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7001 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6997 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1113) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791682765247∈X
  · exact n6998 _c _card _cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6999 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6995 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1114) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:35184094183423∈X
  · exact n6996 _c _card _cover (admitChoice h (req 35184094183423 hp) (FermatWindowSuccessorSieve.kill35184094183423 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6997 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6993 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1115) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:25895446249471∈X
  · exact n6994 _c _card _cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6995 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6991 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1116) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n6992 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6993 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6989 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1118) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6473861562367∈X
  · exact n6990 _c _card _cover (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6991 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6987 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1119) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n6988 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6989 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6985 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1122) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n6986 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6987 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6983 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1123) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n6984 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6985 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6981 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1124) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:3236980172827∈X
  · exact n6982 _c _card _cover (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6983 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6979 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1125) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:404616347647∈X
  · exact n6980 _c _card _cover (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6981 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6977 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatWindowSuccessorSieve.s1128) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:239447164927∈X
  · exact n6978 _c _card _cover (admitChoice h (req 239447164927 hp) (FermatRank56Midwindow.kill239447164927 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6979 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6975 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s104 FermatRank56Midwindow.set564) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360786951∈X
  · exact n6976 _c _card _cover (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6977 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n6975
