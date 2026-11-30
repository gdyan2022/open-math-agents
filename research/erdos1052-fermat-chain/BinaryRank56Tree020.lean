import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Context
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Tree018
import BinaryRank56Tree019

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n265 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set724) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 70369817919487∈X
  · exact n266 c (admitChoice h (req 70369817919487 hp) (kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n267 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n284 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set382 set701) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n286 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set386 set518) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n288 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set390 set690) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n290 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set392 set695) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n292 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set395 set697) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set398 set447) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set400 set704) : False := by
  exact c.close set400 set704 h 1219767446077951 31 13953160020955773063706422960189809982333546427426096871985643866198251903462329992034584951871504384 6976580010477893691307879936399126504813844419368916882899085531607894539515584858425027470488613211 [30208163937079151,145359932194208460] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n297 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set374 set692) : False := by
  exact c.close set374 set692 h 1219767446077951 32 27252265665929244265051607344120722621745207866066595453096960676168460748949863265692548734124032 13626132832964652559559536342672168963297078535922157005628360532930755069126876765565239118653147 [14330554022644702,21936610332864346,50561713824344850] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n295 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set374 set704) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 828652498124287∈X
  · exact n296 c (admitChoice h (req 828652498124287 hp) (kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n297 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set374 set706) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 323137607512171∈X
  · exact n294 c (admitChoice h (req 323137607512171 hp) (kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n295 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set374 set708) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 281474439839743∈X
  · exact n292 c (admitChoice h (req 281474439839743 hp) (kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n293 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
