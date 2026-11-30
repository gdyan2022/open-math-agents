import FermatFixedPoolForest
import LowBinaryRankBounds

/-! An arbitrary complete pool of small ordinary primes in the low branch.
Only unspent core or pool targets can terminate a non-pure path above the
cutoff. The canonical selected pool consists of its actual divisors of n. -/
namespace FermatFixedPoolActual
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open EarlierPairArithmetic.FermatOddSources (unique shift)
open FermatFixedPoolForest (ratio budget)

def selected (n:ℕ) (L:Finset ℕ) := L.filter (·∈n.primeFactors)
def remaining (n y:ℕ) (L:Finset ℕ) := outside n y\selected n L
def available (X:Finset ℕ) :=
  (({223,7933,19423}:Finset ℕ)∪X).filter (fun r=>∀u∈X,¬r∣u+1)

theorem actual {n y m B:ℕ} (h:Branch n y m) (L:Finset ℕ)
    (legal:selected n L⊆outside n y) (complete:∀p∈outside n y,p≤B → p∈L)
    {pureCost:ℚ} (smooth:∀T:Finset ℕ,(∀p∈T,B<p) → (∀p∈T,p%2=1) →
      (∀p∈T,∀r:ℕ,r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y) → (∑p∈T,2/((p:ℚ)+1))≤pureCost)
    (small:budget B (available (selected n L)).card pureCost<1) :
    ratio (remaining n y L)*(1-budget B (available (selected n L)).card pureCost)≤1 := by
  let X:=selected n L
  let P:=remaining n y L
  let S:Finset ℕ:={65537,y}
  let U:=ordinary n S
  let C:Finset ℕ:={223,7933,19423}
  have co:core⊆U:=base h
  have po:P⊆U:=fun p hp=>(mem_sdiff.mp (mem_sdiff.mp hp).1).1
  have xo:X⊆U:=fun p xp=>(mem_sdiff.mp (legal xp)).1
  have fo:C⊆U:=(show C⊆core by decide +kernel).trans co
  have pf {p:ℕ} (pm:p∈U):p∈n.primeFactors:=mem_of_mem_erase (mem_filter.mp pm).1
  have data {p:ℕ} (pm:p∈U) : p≠2 ∧ p≠y ∧ p≠65537:=by
    have off: p∉({65537,y}:Finset ℕ):=(mem_filter.mp pm).2
    exact ⟨(prime pm).2,fun e=>off (by simp [e]),fun e=>off (by simp [e])⟩
  have simpleP {p:ℕ} (pm:p∈U) : n.factorization p=1 :=
    simple h (pf pm) (data pm).1 (data pm).2.1 (data pm).2.2
  have collision {u v r:ℕ} (um:u∈U) (vm:v∈U) (rm:r∈U) (ur:r∣u+1) (vr:r∣v+1) : u=v :=
    unique h.perfect (prime rm).1 (data rm).1 (simpleP rm) (pf um) (pf vm)
      (by simpa only [shift,simpleP um,pow_one,add_comm] using ur)
      (by simpa only [shift,simpleP vm,pow_one,add_comm] using vr)
  have availableO:available X⊆U:=fun r hr=>((mem_union.mp (mem_filter.mp hr).1).elim (fun x=>fo x) (fun x=>xo x))
  have spent:∀r∈core,r∉C → ∃t∈core,r∣t+1:=by decide +kernel
  have atCut (p:ℕ) (pm:p∈P) : B<p:=by
    by_contra! le
    exact (mem_sdiff.mp pm).2 (mem_filter.mpr ⟨complete p (mem_sdiff.mp pm).1 le,pf (po pm)⟩)
  apply FermatFixedPoolForest.bound P (available X) (z:=65537) (y:=y)
    (fun p pm=>⟨(prime (po pm)).1,(data (po pm)).1,atCut p pm⟩) _ _ smooth small
  · intro p pm q qm r rm pe qe
    exact collision (po pm) (po qm) ((mem_union.mp rm).elim (fun x=>po x) (fun x=>availableO x)) pe qe
  · intro p pm leaf r rp r2 edge
    by_cases z:r=65537
    · exact Or.inl z
    by_cases e:r=y
    · exact Or.inr (Or.inl e)
    have pO:=po pm
    have rf:=step h (pf pO) (data pO).1 (data pO).2.1 (data pO).2.2 rp r2 edge
    have rO:r∈U:=mem_filter.mpr ⟨mem_erase.mpr ⟨r2,rf⟩,by simp [S,z,e]⟩
    apply Or.inr (Or.inr (mem_filter.mpr ⟨?_,?_⟩))
    · by_cases c:r∈core
      · apply mem_union_left
        by_contra no
        obtain ⟨t,tc,dv⟩:=spent r c no
        have same:=collision pO (co tc) rO edge dv
        exact (mem_sdiff.mp (mem_sdiff.mp pm).1).2 (same ▸ tc)
      · apply mem_union_right
        by_contra no
        have rP:r∈P:=mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨rO,c⟩,no⟩
        exact leaf r rP edge
    · intro u um dv
      have same:=collision pO (xo um) rO edge dv
      exact (mem_sdiff.mp pm).2 (same ▸ um)

theorem available_le (n:ℕ) (L:Finset ℕ) : (available (selected n L)).card≤3+L.card := by
  have a:=card_le_card (filter_subset (fun r=>∀p∈selected n L,¬r∣p+1) (({223,7933,19423}:Finset ℕ)∪selected n L))
  have u:=card_union_le ({223,7933,19423}:Finset ℕ) (selected n L)
  have size:({223,7933,19423}:Finset ℕ).card=3:=by decide
  have sel:(selected n L).card≤L.card:=card_le_card (filter_subset _ _)
  unfold available
  omega

end FermatFixedPoolActual
#print axioms FermatFixedPoolActual.actual
#print axioms FermatFixedPoolActual.available_le
