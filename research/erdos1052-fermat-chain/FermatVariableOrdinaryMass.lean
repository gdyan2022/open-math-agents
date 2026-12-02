import FermatVariablePrefixMass
import FermatErasedProductBound
import FermatNextOrdinaryState
import FermatRankMassLookahead

/-! Variable cardinality and exponent bounds for an exact ordinary prefix.
The large power stays symbolic throughout the proof. -/
namespace FermatVariableOrdinaryMass
open FermatNextOrdinaryState (State knownSet)
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)
open FermatFixed8039Phase (y)

theorem finish {n m last R N d L V A J : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (M:ℕ) (high:M≤n.factorization 2) (few : (ordinary n {65537,y}).card≤J) {xs : List ℕ} (st : State n xs last)
    (lc : 0<L) (limit : (L≤last+1 ∧ L≤2^128) ∨ (1<L ∧ 2<ratio N d*unit (L-1)))
    (cnt : J+3≤R+(knownSet xs).card) (den : 0<d)
    (val : (∏p∈knownSet xs,unit p)=ratio N d) (raw : (∏p∈knownSet xs,p)≤V)
    (ac : A+38+J≤2*M) (ss : List ℕ) (test : FermatErasedProductBound.check A L R d V (ratio N d) ss=true) : False := by
  let F:=knownSet xs
  let U:=n.primeFactors\F
  have sub : F⊆ordinary n {65537,y}:=union_subset (base h)
    (fun _ pm=>(mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have weights {p:ℕ} (po:p∈ordinary n {65537,y}) : weight n p=p:=by
    have off:=(mem_filter.mp po).2
    simp only [weight,simple h (mem_of_mem_erase (mem_filter.mp po).1) (prime po).2
      (fun e=>off (by simp [e])) (fun e=>off (by simp [e])),pow_one]
  have cost : (∏p∈F,weight n p)≤V := (prod_congr rfl (fun p mem=>weights (sub mem))).le.trans raw
  obtain ⟨_,sz,pos,perf⟩:=FermatPrefixComponent.prepare h F sub few cnt val
  have large:=FermatVariablePrefixMass.bound h M high few sub cost ac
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
  exact FermatErasedProductBound.impossible ss test lc all large den le_rfl sz le_rfl perf

end FermatVariableOrdinaryMass
#print axioms FermatVariableOrdinaryMass.finish
