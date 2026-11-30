import FermatSymbolicOddLayers

/-! Each squarefree factor in a product has two primes, or has one
prime and earns a distinct additional successor. -/
namespace FermatSquarefreeLayerRank
open Finset

theorem two_per {I E:Finset ℕ} {Y:ℕ} (C:ℕ→ℕ) (sf:Squarefree Y)
    (prod:∏i∈I,C i=Y) (big:∀i∈I,1<C i) (rel:ℕ→ℕ→Prop)
    (emit:∀i∈I,(C i).Prime → ∃p∈E,rel (C i) p)
    (unique:∀i∈I,∀j∈I,(C i).Prime → (C j).Prime → ∀p∈E,rel (C i) p → rel (C j) p → C i=C j) :
    2*I.card ≤ Y.primeFactors.card+E.card:=by
  classical
  let F (i:ℕ):=(C i).primeFactors
  let J:=I.filter (fun i=>(C i).Prime)
  have dvd {i:ℕ} (mi:i∈I):C i∣Y:=prod ▸ dvd_prod_of_mem C mi
  have parts {i:ℕ} (mi:i∈I):F i⊆Y.primeFactors:=Nat.primeFactors_mono (dvd mi) sf.ne_zero
  have non {i:ℕ} (mi:i∈I):0<(F i).card:=by
    have large:=big i mi
    obtain ⟨p,pr,pd⟩:=Nat.exists_prime_and_dvd large.ne'
    exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pr,pd,(Nat.zero_lt_one.trans large).ne'⟩⟩
  have pair:(↑I:Set ℕ).PairwiseDisjoint F:=by
    intro i mi j mj ne
    apply Finset.disjoint_left.mpr
    intro p pi pj
    have sub:({i,j}:Finset ℕ)⊆I:=insert_subset mi (singleton_subset_iff.mpr mj)
    have div:=prod_dvd_prod_of_subset _ _ C sub
    rw [prod_pair ne,prod] at div
    exact (Nat.squarefree_iff_prime_squarefree.mp sf) p (Nat.prime_of_mem_primeFactors pi)
      ((Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors pi) (Nat.dvd_of_mem_primeFactors pj)).trans div)
  have included:I.biUnion F⊆Y.primeFactors:=by
    intro p mp
    obtain ⟨i,mi,pm⟩:=mem_biUnion.mp mp
    exact parts mi pm
  have available:=card_le_card included
  rw [card_biUnion pair] at available
  have single {i:ℕ} (mi:i∈I) (one:(F i).card=1):(C i).Prime:=by
    obtain ⟨p,eq⟩:=card_eq_one.mp one
    have pm:p∈F i:=eq ▸ mem_singleton_self _
    have all:∏p∈F i,p=C i:=Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd (dvd mi))
    rw [eq,prod_singleton] at all
    exact all ▸ Nat.prime_of_mem_primeFactors pm
  have incl:J⊆I:=filter_subset _ _
  have inc1:J.card≤∑i∈J,(F i).card:=by
    calc J.card=∑_i∈J,1:=by simp
         _ ≤ _ :=sum_le_sum (fun _ hi=>non (incl hi))
  have inc2:(I\J).card*2≤∑i∈I\J,(F i).card:=by
    calc (I\J).card*2=∑_i∈I\J,2:=by simp
         _ ≤ _ :=sum_le_sum (fun i hi=>by
           obtain ⟨mi,no⟩:=mem_sdiff.mp hi
           have off:¬(C i).Prime:=fun p=>no (mem_filter.mpr ⟨mi,p⟩)
           have pos:=non mi
           by_contra! tiny
           exact off (single mi (by omega)))
  have supplied (i:ℕ) (hi:i∈J):∃p∈E,rel (C i) p:=emit i (incl hi) (mem_filter.mp hi).2
  let take (i:ℕ):=if h:i∈J then (supplied i h).choose else 0
  have fact {i:ℕ} (hi:i∈J):take i∈E ∧ rel (C i) (take i):=by
    rw [show take i=(supplied i hi).choose from dif_pos hi]
    exact (supplied i hi).choose_spec
  have extra:J.card≤E.card:=by
    apply card_le_card_of_injOn take (fun _ hi=>(fact hi).1)
    intro i mi j mj same
    have ip:=(mem_filter.mp mi).2
    have jp:=(mem_filter.mp mj).2
    have eq:=unique i (incl mi) j (incl mj) ip jp (take i) (fact mi).1 (fact mi).2 (same ▸ (fact mj).2)
    by_contra ne
    have di:=Finset.disjoint_left.mp (pair (incl mi) (incl mj) ne)
    have ii:C i∈F i:=Nat.mem_primeFactors.mpr ⟨ip,dvd_rfl,ip.ne_zero⟩
    have jj:C j∈F j:=Nat.mem_primeFactors.mpr ⟨jp,dvd_rfl,jp.ne_zero⟩
    exact di ii (eq ▸ jj)
  have sums:=sum_sdiff (f:=fun i=>(F i).card) incl
  have cards:=card_sdiff_add_card_eq_card incl
  omega

end FermatSquarefreeLayerRank
#print axioms FermatSquarefreeLayerRank.two_per
