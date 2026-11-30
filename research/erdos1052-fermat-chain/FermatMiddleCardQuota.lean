import FermatOrdinaryRatioQuota
import BinaryRank56Initial
import BinaryRank56Context
import FermatMiddleWideStates

/-! The least possible extra prime controls the remaining abundance below a cardinality cap. -/
namespace FermatMiddleCardQuota
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual
open FermatRank56Midwindow (Context repeatFactor pureCost nonnegative)

theorem exhausted {J t:ℕ} {X Y P:Finset ℕ} (c:Context J X)
    (few:X.card≤15) (box:Bounds X Y P) (tp:0<t) (least:∀p∈P\Y,t≤p)
    (gap:repeatFactor*(ratio Y*(1+1/(t:ℚ))^(15-Y.card)) <
      target*(1-budget 3000000000000000 (slots Y P) pureCost)) : False := by
  have lower:=FermatOrdinaryRatioQuota.quota box.lower few tp (fun p hp=>least p
    (mem_sdiff.mpr ⟨box.upper (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩))
  have n : ((available X).card:ℚ)≤(slots Y P:ℚ):=by exact_mod_cast slots_valid box
  have le : budget 3000000000000000 (available X).card pureCost≤budget 3000000000000000 (slots Y P) pureCost :=
    add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n (by norm_num)) (by norm_num)) le_rfl
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left le 1) (by norm_num [target])).trans
    (c.low.trans (mul_le_mul_of_nonneg_left lower nonnegative)))) gap

end FermatMiddleCardQuota
#print axioms FermatMiddleCardQuota.exhausted
