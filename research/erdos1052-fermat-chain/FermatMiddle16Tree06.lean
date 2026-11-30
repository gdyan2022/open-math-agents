import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatMiddle16Sets00
import FermatMiddle16Tree05
import FermatMiddleCardQuota
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets14
import FermatRank60Sets15

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v223 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set709) : False := by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact v224 c few miss (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v225 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v221 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set712) : False := by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact v222 c few miss (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v223 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v219 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set715) : False := by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact v220 c few miss (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v221 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v217 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set720) : False := by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact v218 c few miss (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v219 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v215 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set724) : False := by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact v216 c few miss (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v217 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v240 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set382 FermatRank56Midwindow.set701) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set382.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v242 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set386 FermatRank56Midwindow.set518) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set386.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v244 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set390 FermatRank56Midwindow.set690) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set390.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v246 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set392 FermatRank56Midwindow.set695) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set392.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v248 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set395 FermatRank56Midwindow.set697) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set395.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v250 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set398 FermatRank56Midwindow.set447) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set398.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v252 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set400 FermatRank56Midwindow.set704) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set400.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v254 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab35 FermatRank56Midwindow.set692) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank58Midwindow.lab35.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v256 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab1196 FermatRank60Midwindow.lab1196) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab1196.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v258 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab1232 FermatRank60Midwindow.lab1232) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab1232.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v259 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set374) : False := by
  exact miss 1 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v257 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank60Midwindow.lab1232) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact v258 c few miss (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v259 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v255 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank58Midwindow.lab60) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact v256 c few miss (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v257 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v253 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set692) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v254 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v255 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v251 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set704) : False := by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact v252 c few miss (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v253 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v249 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set706) : False := by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact v250 c few miss (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v251 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v247 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set708) : False := by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact v248 c few miss (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v249 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v245 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set710) : False := by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact v246 c few miss (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v247 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v243 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set713) : False := by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact v244 c few miss (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v245 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v241 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set716) : False := by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact v242 c few miss (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v243 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v239 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set374 FermatRank56Midwindow.set722) : False := by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact v240 c few miss (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v241 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v262 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set387 FermatRank56Midwindow.set515) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set387.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v264 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set396 FermatRank56Midwindow.set698) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set396.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v266 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab30 FermatRank58Midwindow.lab36) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank58Midwindow.lab30.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v268 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l3 FermatRank58Midwindow.lab63) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l3.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v270 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l10 l10) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l10.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v272 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l15 l15) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l15.card).trans_le (card_le_card h.lower))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v272
