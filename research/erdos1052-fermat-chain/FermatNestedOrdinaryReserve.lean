import FermatSecondOrdinaryReserve
import FermatMultiplierWindowAmplification

/-! Removing a known ordinary prefix deducts only those of its labels
that exceed each specified cutoff. The three unusual weights remain. -/
namespace FermatNestedOrdinaryReserve
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (State knownSet)
open FermatWindowRankByPrefix (far)
open FermatProtectedOrdinaryReserve (unusual weight_of_ordinary)
open FermatResidualActual (weight)

def used (xs:List ℕ) (W:ℕ) : ℕ := (xs.toFinset.filter (W<·)).card
def reserve (n:ℕ) (xs:List ℕ) (W:ℕ) : Finset ℕ :=
  (n.primeFactors\knownSet xs).filter (fun p=>W<weight n p)

theorem special {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    ∀p∈unusual,10^60<weight n p := by
  obtain ⟨_,ez,ey⟩:=FermatFixed8039Box.powers h bad
  have high:=FermatFixed8039Higher.partner_phase h
  change 8≤n.factorization y at ey
  change 65536∣n.factorization y at high
  have ey16:16≤n.factorization y:=(by decide : 16≤65536).trans (Nat.le_of_dvd (by omega : 0<n.factorization y) high)
  have a:198529729136≤n.factorization 2:=by
    by_contra! sm
    exact bad (FermatLastBinaryPeriod.squarefree_below h sm)
  intro p pm
  simp only [unusual,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl
  · exact (by decide : (10:ℕ)^60<2^200).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 200≤n.factorization 2))
  · exact (by decide : (10:ℕ)^60<65537^16).trans_le (Nat.pow_le_pow_right (by decide) ez)
  · exact (by decide : (10:ℕ)^60<y^16).trans_le (Nat.pow_le_pow_right (by decide) ey16)

theorem count {n m last W k:ℕ} {xs:List ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (st:State n xs last) (bound:W≤10^60) (quota:k≤(far n y W).card):
    k+3 ≤ (reserve n xs W).card + used xs W := by
  let F:=knownSet xs
  let H:=far n y W
  have fo:F⊆ordinary n {65537,y}:=union_subset (base h) (fun _ pm=>
    (mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have ordinaryH:H⊆ordinary n {65537,y}:=fun _ pm=>(mem_sdiff.mp (mem_filter.mp pm).1).1
  have off {p:ℕ} (po:p∈ordinary n {65537,y}):p∉unusual:=by
    intro ex
    have no:=(mem_filter.mp po).2
    rcases (show p=2 ∨ p=65537 ∨ p=y by simpa only [unusual,mem_insert,mem_singleton] using ex) with b|z|v
    · exact (prime po).2 b
    · exact no (by simp [z])
    · exact no (by simp [v])
  have du:Disjoint unusual H:=disjoint_left.mpr (fun _ us hs=>off (ordinaryH hs) us)
  have sp:∀p∈unusual,p∈n.primeFactors:=by
    intro p hp
    rcases (show p=2 ∨ p∈({65537,y}:Finset ℕ) by simpa only [unusual,mem_insert,mem_singleton] using hp) with b|v
    · exact b ▸ FermatK4CutoffPrimes.binary h
    · obtain ⟨pr,_,sq⟩:=(h.repeats p).mp v
      exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have sub:unusual∪H⊆reserve n xs W ∪ xs.toFinset.filter (W<·):=by
    intro p pm
    rcases mem_union.mp pm with un|am
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨sp p un,fun fp=>off (fo fp) un⟩,
          bound.trans_lt (special h bad p un)⟩)
    · have lt:W<p:=(mem_filter.mp am).2
      by_cases member:p∈F
      · have outside: p∉core:=(mem_sdiff.mp (mem_filter.mp am).1).2
        exact mem_union_right _ (mem_filter.mpr ⟨(mem_union.mp member).resolve_left outside,lt⟩)
      · have po:=ordinaryH am
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp po).1,member⟩,
          (weight_of_ordinary h po).symm ▸ lt⟩)
  have le:=(card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint du,show unusual.card=3 by decide] at le
  change k+3≤(reserve n xs W).card+(xs.toFinset.filter (W<·)).card
  change k≤H.card at quota
  omega

theorem antitone {n W V:ℕ} {xs:List ℕ} (le:W≤V): reserve n xs V⊆reserve n xs W :=
  fun _ hp=>mem_filter.mpr ⟨(mem_filter.mp hp).1,le.trans_lt (mem_filter.mp hp).2⟩

end FermatNestedOrdinaryReserve
#print axioms FermatNestedOrdinaryReserve.count
