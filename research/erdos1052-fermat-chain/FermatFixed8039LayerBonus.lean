import FermatFixed8039LeastLayer
import FermatFixed8039DivisorCount

/-! Every nontrivial odd divisor supplies a prime of order strictly
larger than twice the initial dyadic exponent. None of those primes
can coincide with either of the two primes in the first 65537 layer. -/
namespace FermatFixed8039LayerBonus
open Finset FermatK4MultiplierWindow FermatFixed8039Phase FermatFixed8039LeastLayer
open FermatOddSources FermatSquarefreeRow7933 FermatFixed8039DivisorCount
open FermatActualExterior FermatBinaryPartition

theorem with_first {b v h Q T:ℕ} (bb:3≤b) (bo:Odd b) (v2:2 ≤ v) (ho:Odd h)
    (full:b^(v*h)+1=2*Q) (base:b^v+1=2*T) (toQ:T∣Q) :
    h.divisors.card+T.primeFactors.card ≤ Q.primeFactors.card+1:=by
  classical
  have qne:Q≠0:=by intro z; simp [z] at full
  let D:=h.divisors.erase 1
  let U:=Q.primeFactors.filter (fun p=>2*v<orderOf (b:ZMod p))
  have pick (d:ℕ) (hd:d∈D) : ∃p∈U,orderOf (b:ZMod p)=2*(v*d):=by
    have div:=Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
    have pos:=Nat.pos_of_mem_divisors (mem_of_mem_erase hd)
    have ne:d≠1:=ne_of_mem_erase hd
    have ge:2 ≤ v*d:=v2.trans (Nat.le_mul_of_pos_right v pos)
    obtain ⟨p,pr,nt,localRoot,ord⟩:=
      OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.primitive_odd_shift bb bo ge
    obtain ⟨k,eq⟩:=div
    have ko:Odd k:=Nat.not_even_iff_odd.mp (fun ev=>ho.not_two_dvd_nat (eq ▸ ev.two_dvd.mul_left d))
    have lift:b^(v*d)+1∣b^(v*h)+1:=by
      rw [eq,←Nat.mul_assoc,pow_mul b (v*d) k]
      simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (b^(v*d)) 1
    have actual:p∣2*Q:=full ▸ localRoot.trans lift
    have qd: p∣Q:=(pr.dvd_mul.mp actual).resolve_left
      (fun t=>nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp t))
    have big:v<v*d:=lt_mul_of_one_lt_right (by omega) (by omega)
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qd,qne⟩,by omega⟩,ord⟩
  let f (d:ℕ):=if h:d∈D then (pick d h).choose else 0
  have facts {d:ℕ} (h:d∈D) : f d∈U ∧ orderOf (b:ZMod (f d))=2*(v*d):=by
    rw [show f d=(pick d h).choose from dif_pos h]
    exact (pick d h).choose_spec
  have bound:D.card≤U.card:=by
    apply card_le_card_of_injOn f (fun _ hd=>(facts hd).1)
    intro i hi j hj same
    have a:=(facts hi).2
    have b:=(facts hj).2
    rw [same] at a
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<v) (by omega)
  have dis:Disjoint T.primeFactors U:=Finset.disjoint_left.mpr (by
    intro p pm hu
    have dd:p∣b^v+1:=base ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pm) 2
    have zero:((b:ZMod p)^v+1)=0:=by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr dd
    have neg:(b:ZMod p)^v = -1:=eq_neg_of_add_eq_zero_left zero
    have turn:(b:ZMod p)^(2*v)=1:=by rw [mul_comm 2 v,pow_mul,neg]; norm_num
    exact (not_lt_of_ge (Nat.le_of_dvd (by omega : 0<2*v) (orderOf_dvd_of_pow_eq_one turn))) (mem_filter.mp hu).2)
  have cover:T.primeFactors∪U⊆Q.primeFactors:=union_subset (Nat.primeFactors_mono toQ qne) (filter_subset _ _)
  have combined:=card_le_card cover
  rw [card_union_of_disjoint dis] at combined
  have one:1∈h.divisors:=Nat.mem_divisors.mpr ⟨one_dvd _,ho.pos.ne'⟩
  have size:D.card+1=h.divisors.card:=Finset.card_erase_add_one one
  omega

theorem bonus {n m:ℕ} (h:Branch n y m) :
    (oddPart (n.factorization 65537)).divisors.card+1≤(half n 65537).primeFactors.card:=by
  let e:=n.factorization 65537
  let k:=e.factorization 2
  let v:=2^k
  let t:=oddPart e
  have eq:v*t=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  obtain ⟨zp,_,zs⟩:=(h.repeats 65537).mp (by simp)
  have ge:2≤e:=(zp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp zs
  have op:Odd t:=Nat.not_even_iff_odd.mp (fun z=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) z.two_dvd)
  have high:13 ≤ k:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp
    (FermatFixed8039FixedPhase.phases h).1
  have v2:2 ≤ v:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
  have g:=(FermatFixed8039Rows.rows h).2
  have form:65537^(v*t)+1=2*half n 65537:=by
    have ff:=g.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree g.2.1] at ff
    rw [eq]
    simpa only [shift,add_comm (1:ℕ)] using ff
  have initial:=twice (by decide : Odd 65537) k
  have dv:first 65537 k∣half n 65537:=by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [initial,←form,pow_mul]
    simpa only [one_pow] using op.nat_add_dvd_pow_add_pow (65537^v) 1
  have combined:=with_first (by decide : 3≤65537) (by decide) v2 op form initial.symm dv
  have two:=FermatFixed8039LeastLayer.two h
  change 2 ≤ (first 65537 k).primeFactors.card at two
  change t.divisors.card+1 ≤ _
  omega

theorem above {n m W:ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    (roots n y).card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+1 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  have gy:=(FermatFixed8039Rows.rows h).1
  have cy:=one_row h gy (by simp) (by decide) ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have cz:=bonus h
  have rt:=row_total h cut
  omega

end FermatFixed8039LayerBonus
#print axioms FermatFixed8039LayerBonus.with_first
#print axioms FermatFixed8039LayerBonus.bonus
