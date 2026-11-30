import FermatDistantOrdinaryPrimes
import FermatNextOrdinaryState

/-! Twenty-one distant ordinary primes and the three nonsimple
components stay outside any known prefix below the decimal cutoff. -/
namespace FermatProtectedOrdinaryReserve
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (State knownSet)
open FermatWindowRankByPrefix (far)
open FermatResidualActual (weight)

def unusual : Finset ℕ := {2,65537,y}
def protectedSet (n:ℕ) := unusual ∪ far n y (10^30)

theorem weight_of_ordinary {n m p:ℕ} (h:Branch n y m) (ord:p∈ordinary n {65537,y}) :
    weight n p=p := by
  have off:=(mem_filter.mp ord).2
  simp only [weight,simple h (mem_of_mem_erase (mem_filter.mp ord).1) (prime ord).2
    (fun e=>off (by simp [e])) (fun e=>off (by simp [e])),pow_one]

theorem special_heavy {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    ∀p∈unusual,10^30<weight n p := by
  obtain ⟨aa,ez,ey⟩:=FermatFixed8039Box.powers h bad
  intro p pm
  simp only [unusual,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl
  · exact (by decide : 10^30<2^128).trans_le (Nat.pow_le_pow_right (by decide) aa)
  · exact (by decide : 10^30<65537^16).trans_le (Nat.pow_le_pow_right (by decide) ez)
  · exact (by decide : 10^30<y^8).trans_le (Nat.pow_le_pow_right (by decide) ey)

theorem data {n m last:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    {xs:List ℕ} (st:State n xs last) (cap:∀p∈xs,p≤10^30) :
    protectedSet n⊆n.primeFactors\knownSet xs ∧ 24≤(protectedSet n).card ∧
    ∀p∈protectedSet n,10^30<weight n p := by
  let O:=ordinary n {65537,y}
  let F:=knownSet xs
  let A:=far n y (10^30)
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
    · have lt : 10^30<p:=(mem_filter.mp am).2
      refine mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp (ao am)).1,?_⟩
      intro fp
      rcases mem_union.mp fp with c | x
      · have low := (show ∀q∈core,q≤19423 by decide +kernel) p c
        omega
      · exact (not_lt_of_ge (cap p (List.mem_toFinset.mp x))) lt
  · constructor
    · change 24≤(unusual∪A).card
      rw [card_union_of_disjoint du,show unusual.card=3 by decide]
      have cnt:21≤A.card:=FermatDistantOrdinaryPrimes.at30 h bad
      omega
    · intro p pm
      rcases mem_union.mp pm with um|am
      · exact special_heavy h bad p um
      · rw [weight_of_ordinary h (ao am)]
        exact (mem_filter.mp am).2

end FermatProtectedOrdinaryReserve
#print axioms FermatProtectedOrdinaryReserve.data
