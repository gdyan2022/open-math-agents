import FermatRankMassLookahead

/-! A known number of components above a fixed cutoff reduces the
largest value that the least remaining component can attain. -/
namespace FermatWeightedNextGap
open Finset FermatAdaptiveSeparation

private theorem sum_cap {A:Finset ℕ} {w:ℕ→ℕ} {r u:ℕ} (sz:A.card≤r)
    (lo:∀p∈A,u<w p) : (∑p∈A,1/(w p:ℚ))≤(r:ℚ)/((u:ℚ)+1) := by
  calc _ ≤ ∑_p∈A,1/((u:ℚ)+1) := sum_le_sum (fun p pm=>one_div_le_one_div_of_le
         (by positivity) (by exact_mod_cast lo p pm))
       _ = (A.card:ℚ)/((u:ℚ)+1) := by rw [sum_const,nsmul_eq_mul];ring
       _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast sz) (by positivity)

theorem first {U H:Finset ℕ} {w:ℕ→ℕ} {R k u W N d:ℕ} (sz:U.card≤R)
    (sub:H⊆U) (cnt:k≤H.card) (higher:∀p∈H,W<w p)
    (eqn:ratio N d*(∏p∈U,unit (w p))=2)
    (test:ratio N d < 2*(1-(((R-k:ℕ):ℚ)/((u:ℚ)+1)+(k:ℚ)/((W:ℚ)+1)))) :
    ∃p∈U,w p≤u := by
  by_contra! miss
  obtain ⟨G,gs,card⟩:=exists_subset_card_eq cnt
  have gu:=gs.trans sub
  have a:=sum_cap (w:=w) (A:=U\G) (u:=u) (r:=R-k)
    (by rw [card_sdiff_of_subset gu,card];omega) (fun p pm=>miss p (mem_sdiff.mp pm).1)
  have b:=sum_cap (A:=G) (w:=w) card.le (fun p pm=>higher p (gs pm))
  have comb:=sum_sdiff (f:=fun (p:ℕ)=>1/(w p:ℚ)) gu
  have mass:=FermatEleventhAbundance.tail_product (fun p:ℕ=>1/(w p:ℚ)) U
    (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  have nn:0≤ratio N d:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have top:=mul_le_mul_of_nonneg_left mass nn
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,1/(w p:ℚ)))≤ratio N d*1 at top
  rw [←mul_assoc,eqn,mul_one] at top
  linarith only [a,b,comb,top,test]

end FermatWeightedNextGap
#print axioms FermatWeightedNextGap.first
