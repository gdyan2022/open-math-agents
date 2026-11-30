import FermatFixed8039UnconditionalTen

/-! A second prime in the partner's first layer increases the odd-divisor
count directly. If that layer is prime, its successor contributes the
same increment outside all three exceptional rows. -/
namespace FermatFixed8039AllLayers
open Finset FermatK4MultiplierWindow FermatFixed8039Phase FermatFixed8039LeastLayer
open FermatOddSources FermatActualExterior FermatSquarefreeRow7933 FermatBinaryPartition
open FermatFixed8039DivisorCount FermatFixed8039LayerBonus

theorem count {n m W H L:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤1300000) :
    (roots n y).card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+2 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  let e:=n.factorization y
  let k:=e.factorization 2
  let v:=2^k
  let t:=oddPart e
  let T:=first y k
  have eq:v*t=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  obtain ⟨yp,_,sq⟩:=(h.repeats y).mp (by simp)
  have ge:2≤e:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
  have op:Odd t:=Nat.not_even_iff_odd.mp (fun d=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) d.two_dvd)
  have high:16 ≤ k:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp
    (FermatFixed8039Higher.partner_phase h)
  have v2:2 ≤ v:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
  have gy:=(FermatFixed8039Rows.rows h).1
  have form:y^(v*t)+1=2*half n y:=by
    have ff:=gy.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree gy.2.1] at ff
    rw [eq]
    simpa only [shift,add_comm (1:ℕ)] using ff
  have initial:2*T=y^v+1:=twice (by decide : Odd y) k
  have dv:T∣half n y:=by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [initial,←form,pow_mul]
    simpa only [one_pow] using op.nat_add_dvd_pow_add_pow (y^v) 1
  have distinct:=with_first (by decide : 3≤y) (by decide) v2 op form initial.symm dv
  have z:=FermatFixed8039LayerBonus.bonus h
  change (roots n y).card+t.divisors.card+(oddPart (n.factorization 65537)).divisors.card+2 ≤ _
  by_cases gains:2 ≤ T.primeFactors.card
  · have all:=row_total h cut
    omega
  have greater:1<T:=by
    have base:=Nat.pow_le_pow_right (by decide : 0<y) (show 1≤v by omega)
    rw [pow_one] at base
    have ybig:4≤y:=by decide
    omega
  have positive:0<T.primeFactors.card:=by
    obtain ⟨p,pp,dvd⟩:=Nat.exists_prime_and_dvd greater.ne'
    exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dvd,(Nat.zero_lt_one.trans greater).ne'⟩⟩
  have tp:T.Prime:=by
    obtain ⟨p,eq⟩:=card_eq_one.mp (by omega : T.primeFactors.card=1)
    have pm:p∈T.primeFactors:=eq ▸ mem_singleton_self _
    have product:=Nat.prod_primeFactors_of_squarefree (gy.2.1.squarefree_of_dvd dv)
    rw [eq,prod_singleton] at product
    exact product ▸ Nat.prime_of_mem_primeFactors pm
  have tm:T∈(half n y).primeFactors:=Nat.mem_primeFactors.mpr ⟨tp,dv,gy.2.1.ne_zero⟩
  have actual: T∈ordinary n {65537,y}:=(mem_sdiff.mp (gy.2.2.2.1 T tm).1).1
  have divide:65536∣v:=pow_dvd_pow 2 high
  have all:=FermatFixed8039UnconditionalTen.extra_source h cut cover size bits cap actual
    (Nat.zero_lt_two.trans_le v2) divide initial.symm
  omega

end FermatFixed8039AllLayers
#print axioms FermatFixed8039AllLayers.count
