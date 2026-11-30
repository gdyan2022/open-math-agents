import FermatExtraMultiplierTable

/-! A nontrivial extra multiplier has no prime divisor below 331. -/
namespace FermatMultiplierCofactorGap
open FermatK4MultiplierWindow FermatBinaryPartition
open FermatExtraMultiplierTable
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
private theorem cover : ∀p : Fin 331, 193≤p.val → p.val.Prime → p.val∈rows.map Prod.fst:=by decide +kernel

theorem least {n y m t p:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (eq:m=12408108071*t) (pr:p.Prime) (dv:p∣t):331≤p:=by
  have lo:=FermatK4First193.least_prime h pr (dv.trans (eq ▸ dvd_mul_left _ _))
  by_contra! lt
  exact excluded h bad eq (cover ⟨p,lt⟩ lo pr) dv

private theorem product (xs:List ℕ) (rough:∀p∈xs,331≤p):331^xs.length≤xs.prod:=by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_le_mul (ih (fun t mt=>rough _ (.tail _ mt))) (rough _ (.head _))).trans_eq (mul_comm _ _)

theorem growth {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    198529729136*331^(m.primeFactorsList.length-2) ≤ n.factorization 2:=by
  obtain ⟨t,eq,tp,_,count⟩:=FermatLastBinaryPeriod.decomposition h bad
  have cap:=(product t.primeFactorsList (fun p mem=>least h bad eq (Nat.prime_of_mem_primeFactorsList mem)
    (Nat.dvd_of_mem_primeFactorsList mem))).trans_eq (Nat.prod_primeFactorsList tp.ne')
  rw [show m.primeFactorsList.length-2=t.primeFactorsList.length by omega,h.exponent,eq,←mul_assoc]
  exact Nat.mul_le_mul_left _ cap

theorem sparse {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    n.factorization 2=198529729136 ∨ 65713340344016≤n.factorization 2:=by
  obtain ⟨t,eq,tp,_,_⟩:=FermatLastBinaryPeriod.decomposition h bad
  by_cases one:t=1
  · exact Or.inl (by rw [h.exponent,eq,one])
  · have lo:=(least h bad eq (Nat.minFac_prime one) (Nat.minFac_dvd t)).trans (Nat.minFac_le tp)
    exact Or.inr (by rw [h.exponent,eq]; omega)
end FermatMultiplierCofactorGap
#print axioms FermatMultiplierCofactorGap.least
#print axioms FermatMultiplierCofactorGap.growth
#print axioms FermatMultiplierCofactorGap.sparse
