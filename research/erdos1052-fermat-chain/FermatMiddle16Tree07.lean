import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets12
import BinaryRank56Sets17
import FermatMiddle16Sets00
import FermatMiddle16Tree06
import FermatMiddleCardQuota
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets15

/-! Cardinality bound for ordinary primes in the middle window. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces Context nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v273 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set380) : False := by
  exact miss 2 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v271 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 l15) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact v272 c few miss (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v273 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v269 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 l22) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact v270 c few miss (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v271 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v267 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 FermatRank58Midwindow.lab63) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v268 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v269 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v265 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set693) : False := by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact v266 c few miss (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v267 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v263 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set698) : False := by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact v264 c few miss (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v265 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v261 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set380 FermatRank56Midwindow.set699) : False := by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact v262 c few miss (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v263 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v276 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab26 FermatRank58Midwindow.lab48) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank58Midwindow.lab26.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v278 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l4 FermatRank58Midwindow.lab51) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l4.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v280 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l11 l11) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l11.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v281 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set384) : False := by
  exact miss 3 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v279 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set384 l11) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact v280 c few miss (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v281 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v277 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set384 FermatRank58Midwindow.lab51) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v278 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v279 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v275 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set384 FermatRank56Midwindow.set516) : False := by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact v276 c few miss (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v277 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v284 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab458 FermatRank58Midwindow.lab57) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab458.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v286 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l5 FermatRank60Midwindow.lab1240) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l5.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v288 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l9 l20) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l9.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v290 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l16 l16) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l16.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v291 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab24) : False := by
  exact miss 4 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v289 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab24 l16) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact v290 c few miss (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v291 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v287 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab24 l20) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact v288 c few miss (admitChoice h (req 1604910353022967 hp) (FermatRank60Midwindow.kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v289 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v285 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank60Midwindow.lab1240) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v286 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v287 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v283 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab24 FermatRank58Midwindow.lab57) : False := by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact v284 c few miss (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v285 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v294 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab474 FermatRank60Midwindow.lab723) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab474.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v296 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l6 FermatRank60Midwindow.lab1254) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l6.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v298 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l12 l12) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l12.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v300 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X l17 l17) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<l17.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v301 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab27) : False := by
  exact miss 5 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v299 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab27 l17) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact v300 c few miss (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v301 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v297 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab27 l23) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact v298 c few miss (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v299 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v295 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank60Midwindow.lab1254) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v296 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v297 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v293 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab27 FermatRank58Midwindow.lab65) : False := by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact v294 c few miss (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v295 c few miss (exclude h req hp (by decide +kernel))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v293
