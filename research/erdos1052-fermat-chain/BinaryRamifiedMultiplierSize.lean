import BinaryTwelvePeriods
import MultiplierRankGrowth

/-! Every extra prime factor of the multiplier on the ramified branch
increases the lower bound for its binary exponent by at least 193. -/
namespace FermatRamifiedMultiplierSize
open FermatK4MultiplierWindow FermatBinaryPartition
open FermatRemainingPeriods (partner divisor)
open FermatWeightedPeriodData (pairs)

private theorem period_primes {v : ℕ×ℕ} (mem : v∈pairs) : v.1.Prime := by
  simp only [FermatWeightedPeriodData.pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> subst v <;> norm_num1

private theorem rough_product (xs : List ℕ) (rough : ∀p∈xs, 193 ≤ p) :
    193^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_le_mul (ih (fun t mt=>rough _ (.tail _ mt))) (rough _ (.head _))).trans_eq (mul_comm _ _)

theorem growth {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    12809531344*193^(m.primeFactorsList.length-2) ≤ n.factorization 2 := by
  obtain ⟨k,mem,shape,dm,_⟩:=FermatTwelveBinaryPeriods.finite h bad
  let v := (FermatGlobalPartnerPeriod.period y,k)
  have hv : v∈pairs := mem
  have first := period_primes hv
  have yp := ((h.repeats y).mp (by simp)).1
  have second : (partner v).Prime := shape ▸ yp
  have dp : 0 < divisor v := Nat.mul_pos second.pos first.pos
  obtain ⟨t,eq⟩ : divisor v∣m := dm
  have tp : 0 < t := by
    have pos:=h.odd.pos
    by_contra! z
    rw [show t=0 by omega,mul_zero] at eq
    omega
  have tm : t∣m := eq ▸ dvd_mul_left _ _
  have ht : 193^t.primeFactorsList.length ≤ t :=
    (rough_product _ (fun p mp=>FermatK4First193.least_prime h (Nat.prime_of_mem_primeFactorsList mp)
      ((Nat.dvd_of_mem_primeFactorsList mp).trans tm))).trans_eq (Nat.prod_primeFactorsList tp.ne')
  have cd := (Nat.perm_primeFactorsList_mul second.ne_zero first.ne_zero).length_eq
  change (divisor v).primeFactorsList.length = _ at cd
  simp only [List.length_append,Nat.primeFactorsList_prime second,Nat.primeFactorsList_prime first,
    List.length_singleton] at cd
  have ct := (Nat.perm_primeFactorsList_mul dp.ne' tp.ne').length_eq
  rw [←eq,List.length_append,cd] at ct
  have exponent : m.primeFactorsList.length-2 = t.primeFactorsList.length := by omega
  have floor := (FermatWeightedPeriodData.bounds v hv).1
  rw [exponent,h.exponent,eq,←mul_assoc]
  exact Nat.mul_le_mul floor ht

theorem sparse {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (cap : n.factorization 2 < 2472239549392) : ∃v∈pairs, n.factorization 2=16*divisor v := by
  obtain ⟨v,mem,dm⟩:=(FermatTwelveBinaryPeriods.criterion h).mpr bad
  obtain ⟨t,eq⟩:=dm
  have tp : 0 < t := by
    have pos:=h.odd.pos
    by_contra! z
    rw [show t=0 by omega,mul_zero] at eq
    omega
  have one : t=1 := by
    by_contra no
    have tm : t∣m := eq ▸ dvd_mul_left _ _
    have lb := (FermatK4First193.least_prime h (Nat.minFac_prime no) ((Nat.minFac_dvd t).trans tm)).trans
      (Nat.minFac_le tp)
    have a := Nat.mul_le_mul (FermatWeightedPeriodData.bounds v mem).1 lb
    rw [mul_assoc,←eq,←h.exponent] at a
    omega
  exact ⟨v,mem,by rw [h.exponent,eq,one,mul_one]⟩

end FermatRamifiedMultiplierSize
