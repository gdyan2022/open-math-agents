import BinaryRank56Clash05
import BinaryRank56Clash12
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets16
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatMiddle16Tree04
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
theorem v184 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set192 FermatRank56Midwindow.set749) : False := by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact v185 c few miss (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v186 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v182 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set192 FermatRank56Midwindow.set752) : False := by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact v183 c few miss (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v184 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v180 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set192 FermatRank56Midwindow.set754) : False := by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact v181 c few miss (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v182 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v191 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set226 FermatRank56Midwindow.set678) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v194 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set275 FermatRank56Midwindow.set467) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v196 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set314 FermatRank56Midwindow.set736) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v198 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set318 FermatRank56Midwindow.set679) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v200 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set324 FermatRank56Midwindow.set737) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v202 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set327 FermatRank56Midwindow.set742) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v204 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set331 FermatRank56Midwindow.set741) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v206 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set337 FermatRank56Midwindow.set738) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v208 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set345 FermatRank56Midwindow.set683) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v210 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set347 FermatRank56Midwindow.set733) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v212 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set351 FermatRank56Midwindow.set519) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v216 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set377 FermatRank56Midwindow.set724) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set377.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v218 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set381 FermatRank56Midwindow.set700) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set381.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v220 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set385 FermatRank56Midwindow.set517) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set385.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v222 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set389 FermatRank56Midwindow.set689) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set389.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v224 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set391 FermatRank56Midwindow.set694) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set391.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v226 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set394 FermatRank56Midwindow.set696) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set394.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v228 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set397 FermatRank56Midwindow.set446) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set397.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v230 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set399 FermatRank56Midwindow.set703) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank56Midwindow.set399.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v232 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank58Midwindow.lab34 FermatRank56Midwindow.set691) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank58Midwindow.lab34.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v234 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab1195 FermatRank60Midwindow.lab1195) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab1195.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v236 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank60Midwindow.lab1231 FermatRank60Midwindow.lab1231) : False := by
  exact (not_lt_of_ge few) ((by decide +kernel : 15<FermatRank60Midwindow.lab1231.card).trans_le (card_le_card h.lower))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v237 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set369) : False := by
  exact miss 0 ((Subset.antisymm h.upper h.lower).trans (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v235 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank60Midwindow.lab1231) : False := by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact v236 c few miss (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v237 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v233 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank58Midwindow.lab59) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact v234 c few miss (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v235 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v231 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set691) : False := by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact v232 c few miss (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v233 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v229 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set703) : False := by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact v230 c few miss (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v231 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v227 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set705) : False := by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact v228 c few miss (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v229 c few miss (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem v225 {J:ℕ} {X:Finset ℕ} (c:Context J X) (few:X.card≤15)
    (miss:∀j:Fin 7,X≠(FermatMiddleWindowMask.finishSet j).toFinset) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set707) : False := by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact v226 c few miss (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact v227 c few miss (exclude h req hp (by decide +kernel))

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.v225
