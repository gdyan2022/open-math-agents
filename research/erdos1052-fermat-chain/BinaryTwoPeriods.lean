import BinaryFivePeriods
import BinaryFixedExclusion2851
import BinaryFixedExclusion3733
import BinaryFixedExclusion7529

/-! Three fixed-partner exclusions reduce the binary square-divisibility
criterion on the eight-hypothesis branch to two explicit multipliers. -/
namespace FermatTwoPeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatRemainingPeriods (partner divisor)
def pairs : List (ℕ×ℕ) := [(1021,4),(8039,1)]
private theorem cover : ∀v∈FermatFivePeriods.pairs, partner v=5473921 ∨ partner v=1433473 ∨
    partner v=1445569 ∨ v∈pairs := by decide +kernel
private theorem subset : ∀v∈pairs,v∈FermatFivePeriods.pairs := by decide +kernel

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈pairs ∧ y=partner (period y,k) ∧ divisor (period y,k)∣m := by
  obtain ⟨k,mem,ident,dm⟩:=FermatFivePeriods.finite h bad
  rcases cover _ mem with f|f|f|good
  · obtain rfl : y=5473921 := ident.trans f
    exact False.elim (FermatFixedExclusion2851.impossible h bad)
  · obtain rfl : y=1433473 := ident.trans f
    exact False.elim (FermatFixedExclusion3733.impossible h bad)
  · obtain rfl : y=1445569 := ident.trans f
    exact False.elim (FermatFixedExclusion7529.impossible h bad)
  · exact ⟨k,good,ident,dm⟩

theorem criterion {n y m : ℕ} (h : Branch n y m) :
    (800595709∣m ∨ 12408108071∣m) ↔ ¬Squarefree (seed n) := by
  have nums : divisor (1021,4)=800595709 ∧ divisor (8039,1)=12408108071 := by decide +kernel
  constructor
  · intro dm
    apply (FermatFivePeriods.criterion h).mp
    rcases dm with h1|h2
    · exact ⟨(1021,4),subset _ (by decide),nums.1 ▸ h1⟩
    · exact ⟨(8039,1),subset _ (by decide),nums.2 ▸ h2⟩
  · intro bad
    obtain ⟨k,mem,_,dm⟩:=finite h bad
    have alt : (period y,k)=(1021,4) ∨ (period y,k)=(8039,1) := by simpa only [pairs,List.mem_cons,List.not_mem_nil,or_false] using mem
    rcases alt with eq|eq
    · exact Or.inl (by simpa only [eq,nums.1] using dm)
    · exact Or.inr (by simpa only [eq,nums.2] using dm)
end FermatTwoPeriods
