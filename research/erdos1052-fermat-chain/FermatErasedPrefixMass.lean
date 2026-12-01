import FermatErasedComponentLower

/-! The lower bound after removal is valid relative to any known ordinary
prefix, even when the omitted label is outside the remaining support. -/
namespace FermatErasedPrefixMass
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatResidualActual (weight)

theorem bound {n m E V J:ℕ} {F:Finset ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤J) (sub:F⊆ordinary n {65537,y})
    (cost:(∏p∈F,weight n p)≤V) (room:E+38+J≤2*198529729136) :
    ∀t:ℕ, 2^E < V*(∏q∈(n.primeFactors\F).erase t,weight n q) := by
  have low : 198529729136≤n.factorization 2 := by
    by_contra! sm
    exact bad (FermatLastBinaryPeriod.squarefree_below h sm)
  have rootsize : (roots n y).card ≤ J := (card_le_card
    (show roots n y⊆ordinary n {65537,y} from
     fun _ hp=>(mem_sdiff.mp (mem_filter.mp hp).1).1)).trans few
  have ey : Even (n.factorization y) := even_iff_two_dvd.mpr
    ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez : Even (n.factorization 65537) := even_iff_two_dvd.mpr
    ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have supp:F⊆n.primeFactors:=fun _ hp=>mem_of_mem_erase (mem_filter.mp (sub hp)).1
  intro t
  by_cases member : t∈n.primeFactors\F
  · have erased := FermatErasedComponentLower.lower h (by decide) ey ez
      (by omega : E+38+(roots n y).card≤2*n.factorization 2) (mem_sdiff.mp member).1
    have inc:F⊆n.primeFactors.erase t:=fun p hp=>mem_erase.mpr
      ⟨fun e=>(mem_sdiff.mp member).2 (e ▸ hp),supp hp⟩
    have swap:n.primeFactors.erase t\F=(n.primeFactors\F).erase t:=by
      ext p
      simp only [mem_sdiff,mem_erase]
      tauto
    have split:=prod_sdiff (f:=weight n) inc
    rw [swap,mul_comm] at split
    exact erased.trans_le (split.symm.le.trans (Nat.mul_le_mul_right _ cost))
  · rw [erase_eq_of_notMem member,mul_comm]
    have total:=FermatBinaryPartition.lower h (by decide) ey ez
    have e : E≤3*n.factorization 2+34-(roots n y).card:=by omega
    have large:2^E<n := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) e).trans_lt total
    exact large.trans_le ((Nat.prod_primeFactors_pow_factorization h.perfect.2.ne').le.trans
      ((prod_sdiff (f:=weight n) supp).symm.le.trans (Nat.mul_le_mul_left _ cost)))

end FermatErasedPrefixMass
#print axioms FermatErasedPrefixMass.bound
