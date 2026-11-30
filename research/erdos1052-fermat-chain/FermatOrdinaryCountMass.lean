import FermatNextOrdinaryState
import FermatRankMassLookahead

/-! Variable cardinality and exponent bounds for an exact ordinary prefix.
The large power stays symbolic throughout the proof. -/
namespace FermatOrdinaryCountMass
open FermatNextOrdinaryState (State knownSet)
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)
open FermatFixed8039Phase (y)

theorem excess {n m last N d J : ℕ} (h : Branch n y m) (few : (ordinary n {65537,y}).card≤J)
    {xs : List ℕ} (st : State n xs last) (val : (∏p∈knownSet xs,unit p)=ratio N d)
    (high : 2≤ratio N d) : False := by
  let F:=knownSet xs
  let U:=n.primeFactors\F
  have sub : F⊆ordinary n {65537,y}:=union_subset (base h)
    (fun _ pm=>(mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  obtain ⟨two,_,pos,perf⟩ := FermatPrefixComponent.prepare (R:=J+3) h F sub few (by omega) val
  change 2∈U at two
  have other : 1≤∏p∈U.erase 2,unit (weight n p):=one_le_prod
    (fun p _=>le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg (weight n p))))
  have gt : (1:ℚ)<unit (weight n 2) := by
    unfold unit
    have positive : (0:ℚ)<weight n 2:=by exact_mod_cast pos 2 two
    exact lt_add_of_pos_right _ (one_div_pos.mpr positive)
  have t : 1<∏p∈U,unit (weight n p):=by
    rw [←mul_prod_erase U (fun r=>unit (weight n r)) two]
    exact gt.trans_le (le_mul_of_one_le_right (by linarith) other)
  have eq : ratio N d*(∏p∈U,unit (weight n p))=2 := perf
  linarith only [eq,high,mul_lt_mul_of_pos_left t (show 0<ratio N d by linarith only [high])]

theorem finish {n m last R N d L V A J : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (few : (ordinary n {65537,y}).card≤J) {xs : List ℕ} (st : State n xs last)
    (lc : 0<L) (limit : (L≤last+1 ∧ L≤2^128) ∨ (1<L ∧ 2<ratio N d*unit (L-1)))
    (cnt : J+3≤R+(knownSet xs).card) (den : 0<d)
    (val : (∏p∈knownSet xs,unit p)=ratio N d) (raw : (∏p∈knownSet xs,p)≤V)
    (ac : A+J≤3*198529729136+34) (ss : List ℕ) (test : FermatRankMassLookahead.check A L R d V (ratio N d) ss=true) : False := by
  let F:=knownSet xs
  let U:=n.primeFactors\F
  have sub : F⊆ordinary n {65537,y}:=union_subset (base h)
    (fun _ pm=>(mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have primeSub : F⊆n.primeFactors:=fun _ mem=>mem_of_mem_erase (mem_filter.mp (sub mem)).1
  have weights {p:ℕ} (po:p∈ordinary n {65537,y}) : weight n p=p:=by
    have off:=(mem_filter.mp po).2
    simp only [weight,simple h (mem_of_mem_erase (mem_filter.mp po).1) (prime po).2
      (fun e=>off (by simp [e])) (fun e=>off (by simp [e])),pow_one]
  have cost : (∏p∈F,weight n p)≤V := (prod_congr rfl (fun p mem=>weights (sub mem))).le.trans raw
  have np : n ≤ V*(∏p∈U,weight n p) := by
    rw [Nat.mul_comm]
    exact (Nat.prod_primeFactors_pow_factorization h.perfect.2.ne').le.trans
      ((prod_sdiff (f:=weight n) primeSub).symm.le.trans (Nat.mul_le_mul_left _ cost))
  obtain ⟨_,sz,pos,perf⟩:=FermatPrefixComponent.prepare h F sub few cnt val
  have a : 198529729136≤n.factorization 2:=by
    by_contra! sm
    exact bad (FermatLastBinaryPeriod.squarefree_below h sm)
  have rs : (roots n y).card≤J := (card_le_card (show roots n y⊆ordinary n {65537,y} from
    fun _ mp=>(mem_sdiff.mp (mem_filter.mp mp).1).1)).trans few
  have ey : Even (n.factorization y) := even_iff_two_dvd.mpr
    ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez : Even (n.factorization 65537) := even_iff_two_dvd.mpr
    ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have large : 2^A < V*(∏p∈U,weight n p) :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show A≤3*n.factorization 2+34-(roots n y).card by omega)).trans_lt
      ((FermatBinaryPartition.lower h (by decide) ey ez).trans_le np)
  have all : ∀p∈U,L≤weight n p:=by
    rcases limit with ⟨lastL,capL⟩|⟨gt,abTest⟩
    · obtain ⟨ab,zb,yb⟩:=FermatFixed8039Box.powers h bad
      intro p mp
      obtain ⟨mem,off⟩:=mem_sdiff.mp mp
      by_cases b:p=2
      · subst p
        exact capL.trans (Nat.pow_le_pow_right (by decide) ab)
      by_cases z:p=65537
      · subst p
        exact capL.trans ((by decide : 2^128≤65537^16).trans (Nat.pow_le_pow_right (by decide) zb))
      by_cases pY:p=y
      · subst p
        exact capL.trans ((by decide : 2^128≤y^8).trans (Nat.pow_le_pow_right (by decide) yb))
      have ord : p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem_erase.mpr ⟨b,mem⟩,by simp [z,pY]⟩
      have oq : p∈outside n y := mem_sdiff.mpr ⟨ord,fun v=>off (mem_union_left _ v)⟩
      rw [weights ord]
      by_contra! small
      exact off (mem_union_right _ (List.mem_toFinset.mpr (st.covered _ oq (by omega))))
    · exact FermatRankMassLookahead.abundance_floor pos perf gt abTest
  exact FermatRankMassLookahead.impossible ss test lc all large den le_rfl sz le_rfl perf

end FermatOrdinaryCountMass
#print axioms FermatOrdinaryCountMass.excess
#print axioms FermatOrdinaryCountMass.finish
