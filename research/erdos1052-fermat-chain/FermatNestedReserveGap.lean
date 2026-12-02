import FermatWeightedNextGap

/-! Three nested reserve sets bound the inverse mass of a remaining component list.
The highest lower bound available for each weight is retained even if the
proposed next endpoint lies above one of the first two thresholds. -/
namespace FermatNestedReserveGap
open Finset FermatAdaptiveSeparation

def inv (u:ℕ) : ℚ := 1/((u:ℚ)+1)

def cost (R u W₁ W₂ W₃ k₁ k₂ k₃:ℕ) : ℚ :=
  (R:ℚ)*inv u - (k₁:ℚ)*(inv u-inv (max u W₁)) -
  (k₂:ℚ)*(inv (max u W₁)-inv (max u W₂)) -
  (k₃:ℚ)*(inv (max u W₂)-inv (max u W₃))

private theorem anti {a b:ℕ} (ab:a≤b) : inv b ≤ inv a := by
  apply one_div_le_one_div_of_le (by positivity : 0<(a:ℚ)+1)
  exact_mod_cast Nat.add_le_add_right ab 1

private theorem slice {U A:Finset ℕ} {w:ℕ→ℕ} {u:ℕ} (inc:A⊆U)
    (lower:∀p∈U,u<w p) :
    (∑p∈U\A,1/(w p:ℚ)) ≤ ((U.card:ℚ)-(A.card:ℚ))*inv u := by
  calc _ ≤ ∑_p∈U\A,inv u := sum_le_sum (fun p pm=>one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast lower p (mem_sdiff.mp pm).1))
       _ = _ := by rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]

theorem first {U A B C:Finset ℕ} {w:ℕ→ℕ} {N d R u W₁ W₂ W₃ k₁ k₂ k₃:ℕ}
    (a:A⊆U) (b:B⊆A) (c:C⊆B) (sz:U.card≤R)
    (ak:k₁≤A.card) (bk:k₂≤B.card) (ck:k₃≤C.card)
    (ab:W₁≤W₂) (bc:W₂≤W₃)
    (ax:∀p∈A,W₁<w p) (bx:∀p∈B,W₂<w p) (cx:∀p∈C,W₃<w p)
    (perfect:ratio N d*(∏p∈U,unit (w p))=2)
    (gap:ratio N d<2*(1-cost R u W₁ W₂ W₃ k₁ k₂ k₃)) :
    ∃p∈U,w p≤u := by
  by_contra! miss
  have s₀:=slice a miss
  have s₁:=slice b (fun p pm=>max_lt (miss p (a pm)) (ax p pm))
  have s₂:=slice c (fun p pm=>max_lt (miss p (a (b pm))) (bx p pm))
  have s₃:=slice (empty_subset C) (fun p pm=>max_lt (miss p (a (b (c pm)))) (cx p pm))
  simp only [sdiff_empty,card_empty,Nat.cast_zero,sub_zero] at s₃
  have parts₀:=sum_sdiff (f:=fun p:ℕ=>1/(w p:ℚ)) a
  have parts₁:=sum_sdiff (f:=fun p:ℕ=>1/(w p:ℚ)) b
  have parts₂:=sum_sdiff (f:=fun p:ℕ=>1/(w p:ℚ)) c
  have t₀:=mul_le_mul_of_nonneg_right (show (U.card:ℚ)≤R by exact_mod_cast sz)
    (show 0 ≤ inv u by unfold inv; positivity)
  have t₁:=mul_le_mul_of_nonneg_right (show (k₁:ℚ)≤A.card by exact_mod_cast ak)
    (sub_nonneg.mpr (anti (le_max_left u W₁)))
  have t₂:=mul_le_mul_of_nonneg_right (show (k₂:ℚ)≤B.card by exact_mod_cast bk)
    (sub_nonneg.mpr (anti (max_le_max_left u ab)))
  have t₃:=mul_le_mul_of_nonneg_right (show (k₃:ℚ)≤C.card by exact_mod_cast ck)
    (sub_nonneg.mpr (anti (max_le_max_left u bc)))
  have top:(∑p∈U,1/(w p:ℚ))≤cost R u W₁ W₂ W₃ k₁ k₂ k₃:=by
    unfold cost
    linarith only [s₀,s₁,s₂,s₃,parts₀,parts₁,parts₂,t₀,t₁,t₂,t₃]
  have mass:=FermatEleventhAbundance.tail_product (fun p:ℕ=>1/(w p:ℚ)) U
    (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  have h:=mul_le_mul_of_nonneg_left mass
    (show 0≤ratio N d from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,1/(w p:ℚ)))≤ratio N d*1 at h
  rw [←mul_assoc,perfect,mul_one] at h
  linarith only [h,gap,top]

end FermatNestedReserveGap
#print axioms FermatNestedReserveGap.first
