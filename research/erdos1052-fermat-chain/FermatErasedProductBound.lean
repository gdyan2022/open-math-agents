import BinaryComponentLookahead
import LowBinaryRankBounds

/-! A finite sequence of upper bounds for individual residual components
terminates at a contradiction with a lower bound on their whole product.
Removal of any one component leaves a prescribed lower bound on the remaining product. -/
namespace FermatErasedProductBound
open Finset FermatAdaptiveSeparation

def check (A L R D V:ℕ) (score:ℚ) : List ℕ → Bool
  | [] => decide (V.size+(2*R*D).size*(2^(R-1)-1)≤A)
  | u::us => decide (score<2*(1-(R:ℚ)/((u:ℚ)+1))) &&
    (decide (u<L) || check A L (R-1) (D*u) (V*u) (score*unit L) us)

private theorem next {U:Finset ℕ} {w:ℕ→ℕ} {N d R u:ℕ} {score:ℚ}
    (cnt:U.card≤R) (rate:ratio N d≤ score) (perfect:ratio N d*(∏p∈U,unit (w p))=2)
    (gap:score<2*(1-(R:ℚ)/((u:ℚ)+1))) : ∃p∈U,w p≤u:=by
  by_contra! miss
  have mass:=FermatEleventhAbundance.tail_product (fun p=>1/(w p:ℚ)) U
    (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  have nn:0≤ratio N d:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have z:=mul_le_mul_of_nonneg_left mass nn
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,1/(w p:ℚ)))≤ratio N d*1 at z
  rw [←mul_assoc,perfect,mul_one] at z
  have upper:(∑p∈U,1/(w p:ℚ))≤(R:ℚ)/((u:ℚ)+1):=by
    calc _ ≤ ∑_p∈U,1/((u:ℚ)+1) := sum_le_sum (fun p mp=>one_div_le_one_div_of_le
             (by positivity) (by exact_mod_cast miss p mp))
         _ = (U.card:ℚ)/((u:ℚ)+1) := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  linarith only [z,upper,rate,gap]

private theorem erase_form (U T:Finset ℕ) (sub:T⊆U) (sz:T.card=U.card-1) :
    ∃p:ℕ,U.erase p=T := by
  by_cases empty:U=∅
  · subst U
    have e:T=∅:=le_antisymm sub (empty_subset _)
    exact ⟨0,by simp [e]⟩
  have positive:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have sizes:=card_sdiff_add_card_eq_card sub
  obtain ⟨p,pm⟩:=card_pos.mp (show 0<(U\T).card by omega)
  obtain ⟨u,no⟩:=mem_sdiff.mp pm
  have subset:T⊆U.erase p:=fun q qm=>mem_erase.mpr ⟨fun e=>no (e ▸ qm),sub qm⟩
  exact ⟨p,(eq_of_subset_of_card_le subset (by rw [card_erase_of_mem u,sz])).symm⟩

theorem impossible {U:Finset ℕ} {w:ℕ→ℕ} {N d D R V A L:ℕ} {score:ℚ}
    (steps:List ℕ) (good:check A L R D V score steps=true) (lp:0<L)
    (minW:∀q∈U,L≤w q) (big:∀t:ℕ,2^A<V*(∏p∈U.erase t,w p))
    (den:0<d) (cap:d≤D) (cnt:U.card≤R) (rate:ratio N d≤ score)
    (perfect:ratio N d*(∏q∈U,unit (w q))=2) : False:=by
  induction steps generalizing U N d D R V score with
  | nil =>
    obtain ⟨T,sub,eq,small⟩:=UnitarySelectedComponents.select den cap cnt
      (fun q hq=>lp.trans_le (minW q hq)) perfect (U.card-1) (Nat.sub_le _ _)
    obtain ⟨p,erase⟩:=erase_form _ _ sub eq
    rw [←erase] at small
    have lo:=of_decide_eq_true (show decide (V.size+(2*R*D).size*(2^(R-1)-1)≤A)=true from good)
    have comp:(∏q∈U.erase p,w q)≤2^((2*R*D).size*(2^(R-1)-1)):=by
      rw [pow_mul]
      exact (small.trans (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cnt 1)) 1))
    have cmp:=Nat.mul_le_mul (Nat.lt_size_self V).le comp
    rw [←pow_add] at cmp
    exact (not_le_of_gt (big p)) (cmp.trans (Nat.pow_le_pow_right (by decide) lo))
  | cons u us ih =>
    obtain ⟨test,more⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨q,qm,qu⟩:=next cnt rate perfect (of_decide_eq_true test)
    have low:=minW q qm
    have step:=Bool.or_eq_true_iff.mp more
    rcases step with done|rec
    · exact (not_lt_of_ge (low.trans qu)) (of_decide_eq_true done)
    have qp:=lp.trans_le low
    have count:(U.erase q).card≤R-1:=by rw [card_erase_of_mem qm]; omega
    have total:ratio (N*(w q+1)) (d*w q)*(∏t∈U.erase q,unit (w t))=2:=by
      rw [←join den qp,mul_assoc,mul_prod_erase U (fun t=>unit (w t)) qm]
      exact perfect
    have grow (t:ℕ):2^A<(V*u)*(∏p∈(U.erase q).erase t,w p):=by
      by_cases e:q=t
      · subst t
        rw [erase_idem]
        exact (big q).trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (qp.trans_le qu)))
      · have remain:q∈U.erase t:=mem_erase.mpr ⟨e,qm⟩
        have comm:(U.erase q).erase t=(U.erase t).erase q:=by
          ext p
          simp only [mem_erase]
          tauto
        have prev:=big t
        rw [←mul_prod_erase (U.erase t) w remain,←Nat.mul_assoc] at prev
        rw [comm]
        exact prev.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qu))
    have sm:unit (w q)≤unit L:=add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by exact_mod_cast lp)
      (by exact_mod_cast low))
    have nn:0≤ratio N d:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have nn2:0≤unit (w q):=add_nonneg zero_le_one (by positivity)
    have r2:ratio (N*(w q+1)) (d*w q)≤ score*unit L:=by
      rw [←join den qp]
      exact mul_le_mul rate sm nn2 (nn.trans rate)
    exact ih rec (fun t ht=>minW t (mem_of_mem_erase ht)) grow (Nat.mul_pos den qp)
      (Nat.mul_le_mul cap qu) count r2 total

end FermatErasedProductBound
#print axioms FermatErasedProductBound.impossible
