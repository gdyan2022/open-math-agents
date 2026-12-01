import FermatProtectedOrdinaryReserve
import BinaryLastPeriod

/-! Seventeen distant ordinary factors and three exceptional components
remain above the 128-bit cutoff. -/
namespace FermatSecondOrdinaryReserve
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (State knownSet)
open FermatWindowRankByPrefix (far)
open FermatResidualActual (weight)

open FermatProtectedOrdinaryReserve (unusual weight_of_ordinary)

def protectedSet (n:ℕ) := unusual ∪ far n y (2^128)

theorem special_heavy {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    ∀p∈unusual,(2^128:ℕ)<weight n p := by
  obtain ⟨_,ez,ey⟩:=FermatFixed8039Box.powers h bad
  have growth : 198529729136≤n.factorization 2 := by
    by_contra! small
    exact bad (FermatLastBinaryPeriod.squarefree_below h small)
  intro p pm
  simp only [unusual,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl
  · exact Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : 128<n.factorization 2)
  · exact (by decide : (2^128:ℕ)<65537^16).trans_le (Nat.pow_le_pow_right (by decide) ez)
  · exact (by decide : (2^128:ℕ)<y^8).trans_le (Nat.pow_le_pow_right (by decide) ey)

theorem data {n m last:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    {xs:List ℕ} (st:State n xs last) (cap:∀p∈xs,p≤(2^128:ℕ)) :
    protectedSet n⊆n.primeFactors\knownSet xs ∧ 20≤(protectedSet n).card ∧
    ∀p∈protectedSet n,(2^128:ℕ)<weight n p := by
  let O:=ordinary n {65537,y}
  let F:=knownSet xs
  let A:=far n y ((2^128:ℕ))
  have fo:F⊆O:=union_subset (base h) (fun _ pm=>(mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have ao:A⊆O:=fun _ pm=>(mem_sdiff.mp (mem_filter.mp pm).1).1
  have off {p:ℕ} (po:p∈O) : p∉unusual := by
    intro pm
    have no:=(mem_filter.mp po).2
    rcases (show p=2 ∨ p=65537 ∨ p=y by simpa only [unusual,mem_insert,mem_singleton] using pm) with b|z|v
    · exact (prime po).2 b
    · exact no (by simp [z])
    · exact no (by simp [v])
  have du : Disjoint unusual A:=disjoint_left.mpr (fun _ um am=>off (ao am) um)
  have sp : ∀p∈unusual,p∈n.primeFactors:=by
    intro p pm
    rcases (show p=2 ∨ p∈({65537,y}:Finset ℕ) by simpa only [unusual,mem_insert,mem_singleton] using pm) with b|v
    · exact b ▸ FermatK4CutoffPrimes.binary h
    · obtain ⟨pr,_,sq⟩:=(h.repeats p).mp v
      exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  constructor
  · intro p pm
    rcases mem_union.mp pm with um|am
    · exact mem_sdiff.mpr ⟨sp p um,fun fp=>off (fo fp) um⟩
    · have lt : (2^128:ℕ)<p:=(mem_filter.mp am).2
      refine mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp (ao am)).1,?_⟩
      intro fp
      rcases mem_union.mp fp with c | x
      · have low := (show ∀q∈core,q≤19423 by decide +kernel) p c
        omega
      · exact (not_lt_of_ge (cap p (List.mem_toFinset.mp x))) lt
  · constructor
    · change 20≤(unusual∪A).card
      rw [card_union_of_disjoint du,show unusual.card=3 by decide]
      have sub : far n y (10^60) ⊆ A := fun p hp=>mem_filter.mpr
        ⟨(mem_filter.mp hp).1,(by decide : (2^128:ℕ)<10^60).trans (mem_filter.mp hp).2⟩
      have cnt:17≤A.card:=(FermatDistantOrdinaryPrimes.at60 h bad).trans (card_le_card sub)
      omega
    · intro p pm
      rcases mem_union.mp pm with um|am
      · exact special_heavy h bad p um
      · rw [weight_of_ordinary h (ao am)]
        exact (mem_filter.mp am).2

end FermatSecondOrdinaryReserve
#print axioms FermatSecondOrdinaryReserve.data
