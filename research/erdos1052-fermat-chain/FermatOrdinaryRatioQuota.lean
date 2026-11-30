import BinaryFixedBoxRules

/-! Contribution of the remaining positions in a finite ordinary-prime prefix. -/
namespace FermatOrdinaryRatioQuota
open Finset FermatFixedPoolForest

theorem quota {O X:Finset ℕ} {j t:ℕ} (sub:O⊆X) (few:X.card≤j) (tp:0<t)
    (far:∀p∈X\O,t≤p) :
    ratio X≤ratio O*(1+1/(t:ℚ))^(j-O.card) := by
  have op:0≤ratio O:=by
    unfold ratio
    exact prod_nonneg (fun p _=>add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p)))
  have point:∀p∈X\O,1+1/(p:ℚ)≤(1+1/(t:ℚ)):=by
    intro p pm
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by exact_mod_cast tp) (by exact_mod_cast far p pm))
  have prod:ratio (X\O)≤(1+1/(t:ℚ))^(X\O).card:=by
    have ub:=prod_le_prod (s:=X\O) (f:=fun (p:ℕ)=>1+1/(p:ℚ)) (g:=fun _=>(1+1/(t:ℚ)))
      (fun p _=>add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p))) point
    simpa only [ratio,prod_const] using ub
  have combine:=prod_sdiff (f:=fun (p:ℕ)=>1+1/(p:ℚ)) sub
  change ratio (X\O)*ratio O=ratio X at combine
  rw [←combine,mul_comm (ratio _) (ratio O)]
  rw [card_sdiff_of_subset sub] at prod
  exact mul_le_mul_of_nonneg_left (prod.trans (pow_le_pow_right₀
    (le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg t))) (Nat.sub_le_sub_right few O.card))) op

end FermatOrdinaryRatioQuota
#print axioms FermatOrdinaryRatioQuota.quota
