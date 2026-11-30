import BinaryWeightedPeriodData
import FermatWeightedDyadicActual

/-! The weighted dyadic supply inequality eliminates thirty of the
forty-two partner periods on the nonsquarefree branch. -/
namespace FermatTwelveBinaryPeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatRemainingPeriods (partner divisor)
open FermatWeightedPeriodData (pairs)

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈pairs ∧ y=partner (period y,k) ∧
      divisor (period y,k)∣m ∧ y∣2^(16*period y)+1 := by
  obtain ⟨k,mem,shape,dm,root⟩:=FermatPeriodFrontier.finite h bad
  refine ⟨k,?_,shape,dm,root⟩
  rcases Bool.or_eq_true_iff.mp (FermatWeightedPeriodData.cover _ mem) with drop|last
  · obtain ⟨row,hr,eq⟩:=List.any_eq_true.mp drop
    have ident : row.1=y := (beq_iff_eq.mp eq).trans shape.symm
    obtain ⟨sup,no⟩:=FermatWeightedPeriodData.obstruction hr
    have ne : y≠65537 := by
      obtain ⟨_,_,v,_⟩:=FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
      exact v
    have low := FermatPeriodFrontier.exponent_lower h bad
    rw [ident] at sup no
    exact False.elim (no (FermatWeightedDyadic.necessary h ne (by omega) _ sup))
  · exact List.contains_iff_mem.mp (of_decide_eq_true last)

theorem criterion {n y m : ℕ} (h : Branch n y m) :
    (∃v∈pairs, divisor v∣m) ↔ ¬Squarefree (seed n) := by
  constructor
  · rintro ⟨v,hv,hm⟩
    exact (FermatPeriodFrontier.criterion h).mp ⟨v,FermatWeightedPeriodData.subset v hv,hm⟩
  · intro bad
    obtain ⟨k,mem,_,dm,_⟩:=finite h bad
    exact ⟨_,mem,dm⟩

def test (m : ℕ) : Bool := pairs.any fun v=>decide (divisor v∣m)

theorem test_iff {n y m : ℕ} (h : Branch n y m) :
    test m=true ↔ ¬Squarefree (seed n) := by
  simpa only [test,List.any_eq_true,decide_eq_true_eq] using criterion h

theorem semiprime {n y m p q : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (hm : m=p*q) (pp : p.Prime) (qp : q.Prime) :
    ∃v∈pairs, m=divisor v ∧ n.factorization 2=16*divisor v ∧
      n.factorization 2 ≤ 17293366984016 := by
  obtain ⟨_,eq,_⟩:=FermatGlobalPartnerPeriod.semiprime h bad hm pp qp
  obtain ⟨k,mem,shape,_,_⟩:=finite h bad
  have mval : m=divisor (period y,k) := by
    change m=partner (period y,k)*period y
    rwa [←shape]
  have aval := h.exponent.trans (congrArg (16*·) mval)
  exact ⟨_,mem,mval,aval,aval ▸ (FermatWeightedPeriodData.bounds _ mem).2⟩

end FermatTwelveBinaryPeriods
