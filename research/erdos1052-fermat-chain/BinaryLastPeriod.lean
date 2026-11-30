import BinaryTwoPeriods
import BinaryFixedExclusion1021

/-! A square factor of the binary shift forces a single repeated partner
and a specific prime divisor pair in the odd multiplier. -/
namespace FermatLastBinaryPeriod
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatRemainingPeriods (partner divisor)

theorem data {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    y=1543489 ∧ period y=8039 ∧ 12408108071∣m := by
  obtain ⟨k,mem,shape,dm⟩:=FermatTwoPeriods.finite h bad
  have opt : (period y,k)=(1021,4) ∨ (period y,k)=(8039,1) := by
    simpa only [FermatTwoPeriods.pairs,List.mem_cons,List.not_mem_nil,or_false] using mem
  rcases opt with one|last
  · have first : y=784129 := shape.trans (one ▸ (by decide : partner (1021,4)=784129))
    subst y
    exact False.elim (FermatFixed1021Box.impossible h bad)
  · have eqy : y=1543489 := shape.trans (last ▸ (by decide : partner (8039,1)=1543489))
    have eqe := congrArg Prod.fst last
    exact ⟨eqy,eqe,by simpa only [last,show divisor (8039,1)=12408108071 by decide +kernel] using dm⟩

theorem criterion {n y m : ℕ} (h : Branch n y m) : (12408108071∣m) ↔ ¬Squarefree (seed n) :=
  ⟨fun t=>(FermatTwoPeriods.criterion h).mp (Or.inr t),fun bad=>(data h bad).2.2⟩

theorem squarefree_below {n y m : ℕ} (h : Branch n y m) (small : n.factorization 2<198529729136) :
    Squarefree (seed n) := by
  by_contra bad
  have lt:=Nat.le_of_dvd h.odd.pos ((criterion h).mpr bad)
  have ex:=h.exponent
  omega

theorem decomposition {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃t : ℕ, m=12408108071*t ∧ 0<t ∧ t∣m ∧ m.primeFactorsList.length=2+t.primeFactorsList.length := by
  obtain ⟨t,mt⟩:=(criterion h).mpr bad
  have pos:=h.odd.pos
  have tp : 0<t := by by_contra! no; rw [show t=0 by omega,mul_zero] at mt; omega
  have e : Nat.Prime 8039 := by norm_num1
  have yp : Nat.Prime 1543489 := ((data h bad).1) ▸ ((h.repeats y).mp (by simp)).1
  have split := (Nat.perm_primeFactorsList_mul yp.ne_zero e.ne_zero).length_eq
  change (12408108071:ℕ).primeFactorsList.length = _ at split
  simp only [Nat.primeFactorsList_prime yp,Nat.primeFactorsList_prime e,List.length_append,List.length_singleton] at split
  have count := (Nat.perm_primeFactorsList_mul (by decide : 12408108071≠0) tp.ne').length_eq
  rw [←mt,List.length_append,split] at count
  exact ⟨t,mt,tp,mt ▸ dvd_mul_left _ _,count⟩

private theorem rough_product (xs : List ℕ) (rough : ∀p∈xs,193≤p) : 193^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_le_mul (ih (fun t mt=>rough _ (.tail _ mt))) (rough _ (.head _))).trans_eq (mul_comm _ _)

theorem growth {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    198529729136*193^(m.primeFactorsList.length-2) ≤ n.factorization 2 := by
  obtain ⟨t,eq,tp,tm,count⟩:=decomposition h bad
  have cap:= (rough_product t.primeFactorsList (fun p mem=>FermatK4First193.least_prime h (Nat.prime_of_mem_primeFactorsList mem)
    ((Nat.dvd_of_mem_primeFactorsList mem).trans tm))).trans_eq (Nat.prod_primeFactorsList tp.ne')
  rw [show m.primeFactorsList.length-2=t.primeFactorsList.length by omega,h.exponent,eq,←mul_assoc]
  exact Nat.mul_le_mul_left _ cap

theorem sparse {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    n.factorization 2=198529729136 ∨ 38316237723248 ≤ n.factorization 2 := by
  obtain ⟨t,eq,tp,tm,_⟩:=decomposition h bad
  by_cases one : t=1
  · exact Or.inl (by rw [h.exponent,eq,one])
  · have lt:=(FermatK4First193.least_prime h (Nat.minFac_prime one) ((Nat.minFac_dvd t).trans tm)).trans (Nat.minFac_le tp)
    exact Or.inr (by rw [h.exponent,eq]; omega)

end FermatLastBinaryPeriod
